# Compare Json with aeson in the json benchmark's results, in time & space.
#
# The benchmark collects the RTS's statistics, so that tasty-bench writes,
# by --csv, each benchmark's mean time & the bytes which it allocates &
# copies in garbage collection, in each iteration. Its peak memory is the
# process's, rather than the benchmark's, so it isn't compared.
#
#   awk -f bench/compare.awk run.csv
#
# writes Json's time, allocation & copying in each dataset & group, as
# ratios to aeson's, & their geometric means, by group & overall.
#
#   awk -f bench/compare.awk old.csv new.csv
#
# writes those ratios in each run & how they changed, as new / old,
# so that aeson, whose code both runs share, controls for the machine's speed,
# & notes changes of time beyond 10% & of allocation beyond 1%.

BEGIN { FS = "," }

FNR == 1 { runs++; next }

{
  if (split($1, part, ".") != 4) next
  if (part[4] ~ /^aeson /) lib = "aeson"
  else if (part[4] ~ /^Json /) lib = "Json"
  else next
  key = part[2] "," part[3]
  time[runs, key, lib] = $2
  alloc[runs, key, lib] = $4
  copied[runs, key, lib] = $5
  if (!((runs, key) in seen)) {
    seen[runs, key] = 1
    keys[runs, ++count[runs]] = key
  }
  if (!(part[3] in grouped)) {
    grouped[part[3]] = 1
    groups[++groupCount] = part[3]
  }
}

# A ratio, or else -1, when either is missing or the divisor is zero.
function ratio(a, b) {
  return (a != "" && b != "" && b + 0 > 0) ? a / b : -1
}

function show(r) { return r < 0 ? "-" : sprintf("%.2f", r) }

# Accumulate a ratio's logarithm in its group's & the overall geometric mean.
function accumulate(group, measure, r) {
  if (r <= 0) return
  logs[group, measure] += log(r); counts[group, measure]++
  logs["all", measure] += log(r); counts["all", measure]++
}

function geomean(group, measure,   n) {
  n = counts[group, measure]
  return n ? exp(logs[group, measure] / n) : -1
}

# Json's ratio to aeson in a run, of a measure.
function versus(run, key, measure) {
  if (measure == "time")
    return ratio(time[run, key, "Json"], time[run, key, "aeson"])
  if (measure == "alloc")
    return ratio(alloc[run, key, "Json"], alloc[run, key, "aeson"])
  return ratio(copied[run, key, "Json"], copied[run, key, "aeson"])
}

function compared(run, key) {
  return ((run, key, "Json") in time) && ((run, key, "aeson") in time)
}

function means(   i, g) {
  printf "\ngeometric means\n"
  for (i = 1; i <= groupCount; i++) {
    g = groups[i]
    printf "%-27s %6s %6s %6s\n", g, show(geomean(g, "time")),
      show(geomean(g, "alloc")), show(geomean(g, "copied"))
  }
  printf "%-27s %6s %6s %6s\n", "all",
    show(geomean("all", "time")), show(geomean("all", "alloc")),
    show(geomean("all", "copied"))
}

function single(   i, key, name, t, a, c) {
  printf "Json / aeson\n%-16s %-10s %6s %6s %6s\n",
    "dataset", "group", "time", "alloc", "copied"
  for (i = 1; i <= count[1]; i++) {
    key = keys[1, i]
    if (!compared(1, key)) continue
    split(key, name, ",")
    t = versus(1, key, "time"); a = versus(1, key, "alloc")
    c = versus(1, key, "copied")
    printf "%-16s %-10s %6s %6s %6s\n",
      name[1], name[2], show(t), show(a), show(c)
    accumulate(name[2], "time", t)
    accumulate(name[2], "alloc", a)
    accumulate(name[2], "copied", c)
  }
  means()
}

function change(old, new) { return (old > 0 && new >= 0) ? new / old : -1 }

function changes(   i, key, name, t0, t1, a0, a1, c0, c1, t, a, c, note) {
  printf "Json / aeson, old & new, & new / old\n"
  printf "%-16s %-10s %6s %6s %6s   %6s %6s %6s   %6s\n", "dataset", "group",
    "time", "", "change", "alloc", "", "change", "copied"
  for (i = 1; i <= count[2]; i++) {
    key = keys[2, i]
    if (!compared(1, key) || !compared(2, key)) continue
    split(key, name, ",")
    t0 = versus(1, key, "time"); t1 = versus(2, key, "time")
    a0 = versus(1, key, "alloc"); a1 = versus(2, key, "alloc")
    c0 = versus(1, key, "copied"); c1 = versus(2, key, "copied")
    t = change(t0, t1); a = change(a0, a1); c = change(c0, c1)
    note = ""
    if (t > 1.1) note = note " slower"
    if (t >= 0 && t < 1 / 1.1) note = note " faster"
    if (a > 1.01) note = note " allocates more"
    if (a >= 0 && a < 1 / 1.01) note = note " allocates less"
    printf "%-16s %-10s %6s %6s %6s   %6s %6s %6s   %6s %s\n", name[1], name[2],
      show(t0), show(t1), show(t), show(a0), show(a1), show(a), show(c), note
    accumulate(name[2], "time", t)
    accumulate(name[2], "alloc", a)
    accumulate(name[2], "copied", c)
  }
  means()
}

END {
  if (runs == 1) single()
  else if (runs == 2) changes()
  else print "usage: awk -f compare.awk run.csv [new.csv]" > "/dev/stderr"
}
