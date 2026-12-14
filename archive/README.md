# Exploratory programs and data

The 77 scripts in this directory record intermediate searches and alternative methods discussed in the [research notes](../notes/README.md). They include abandoned approaches and versions with different parameter choices. For the checks cited in the final report, start with the [30 documented programs](../experiments/README.md) and their [recorded outputs](../experiments/results/README.md).

**Known issue.** The pruning rule in [extra_cycle.js](extra_cycle.js) can discard admissible branches. Do not infer a bound from this draft. The level search reported in Section 42 uses [check_levels_fast.js](../experiments/check_levels_fast.js). A [reference implementation](../experiments/check_levels_reference.js) compares the searches at smaller bounds.

## Where to look

| Topic | Programs and records |
| --- | --- |
| A trajectory with 24 prime jumps | [schedule.py](schedule.py), [chain_calc.py](chain_calc.py), [find_chain.py](find_chain.py), [s1350.json](s1350.json) and [found_chain.json](found_chain.json) |
| Projected cycles and levels | [full_cycle.js](full_cycle.js), [level_check.js](level_check.js), [speed.js](speed.js), [bicycle.js](bicycle.js), the `dprog` variants and [cyc18.txt](results/cyc18.txt) |
| Reverse paths | The `back` and `reversal` programs and the [capped](results/rev_cap.log) and [uncapped](results/rev_uncap.log) records |
| Ratios and anchors | The six `ratio` programs, [anchors.js](anchors.js), [anchor records](results/anchres.txt) and the `ratios*.dat` files in [results](results/) |
| Paths with three prime bases | [triple.py](triple.py), [trword.py](trword.py), [search3.py](search3.py) and the [search log](results/search3.log) |
| Sieve functions and weights | The `dhr_`, `w3` and `wlp` scripts |
| Peak path data | [pk.json](pk.json) |

## The chain data

The schedule in [s1350.json](s1350.json) is read by both the search and the calculation scripts. The search record in [found_chain.json](found_chain.json) contains integers well beyond the exact range of IEEE 754 double precision. Use an arbitrary-precision integer reader to preserve all digits. The [standalone verifier](../experiments/verify_chain.py) contains its own data and does not depend on the search environment.

## Reading the drafts

Some scripts execute on import, require NumPy or involve large enumerations. The schedule and chain searches write JSON files. The candidate filter in [prime_fast.py](prime_fast.py) looks for a particular OpenSSL DLL in a Windows Python installation. Its base-2 test is only a search filter.

The [historical outputs](results/) include plain console dumps. JavaScript object displays in these files may contain unquoted keys or `Infinity` and need not be valid JSON. Times, search limits and counts refer to the recorded runs.

Equivalent drafts are generally stored once. The versions of `auditlevel.js`, `clocks.py`, `linear_proof.py`, `roots_check.py` and `w3proof.py` used for the final checks appear in [experiments](../experiments/) as `check_levels_reference.js`, `check_clocks.py`, `check_linear.py`, `check_roots.py` and `check_pairs.py`, respectively. The local copy of `triple.py` is retained for imports by `trword.py`.
