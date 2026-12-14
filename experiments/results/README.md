# Recorded outputs

These files preserve results from earlier computations. Text labels have been translated into English. Program names and parameter ranges are described in the [guide to the checks](../README.md).

| Record | What it covers |
| --- | --- |
| [Initial check](initial-check.txt) | Three example trajectories and aggregate counts for 4,999 inputs |
| [Endpoint search](endpoints_full.log) | Reverse search through final center 200,000 |
| [Loss budgets](verified_budget.log) | Odd thresholds from 9 through 21 |
| [Neighbor bounds](check_pairs.log) | Contributions and comparisons in the two-neighbor estimate |
| [Phase counts](phases108.log) | Histories and sums at loss cutoff 108 |
| [LCM checks](full_lcm.log) | Projected models and weighted sums |
| [Earlier cycle search](cycles_full.log) | Search parameters and the surviving branches for each case |
| Level searches at [22](levels-22.txt), [24](levels-24.txt), [26](levels-26.txt) and [28](levels-28.txt) | The completed larger searches for Section 42 |

In the level records, `raw` counts proposed continuations, `kept` counts those retained during the search, `end` is the last clock reached and `live` counts survivors at the cutoff. The highest completed bound was 28. No conclusion is drawn from the unfinished search at 30.

See also the [Lean check record](../../Lean_check.txt) and [outputs from exploratory programs](../../archive/results/).
