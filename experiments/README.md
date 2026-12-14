# Guide to the finite computations

These 30 programs check individual examples, identities, finite searches and numerical inequalities used in the research notes. The distinction between a genuine trajectory and a projected one matters. A canonical input starts with fuel $n^2-1$ at clock $n+1$. A modular model retains only part of this information. A path through a model may have no canonical starting point.

The computations leave the long-interval lower bound open. None establishes that infinitely many inputs satisfy the hypotheses of the reductions in Lean.

## Running a check

Use Python 3.10 or later and a current Node.js release. All programs use their respective standard libraries. Keep the scripts together and run commands from their directory. Leave Python assertions enabled by omitting `-O` and `-OO` and leaving `PYTHONOPTIMIZE` unset.

For a first look at the recurrence, the explicit example and the small cycle searches, use

```sh
python check_twin.py --limit 5000
python verify_chain.py
node check_levels_reference.js
```

In the tables below, invoke a `.py` file with `python` and a `.js` file with `node`. Unless an option is shown, the program uses fixed parameters. Part letters and section numbers refer to the extended research notes. The article uses its own numbering.

## Trajectories and inverse paths

| Program | Scope and options |
| --- | --- |
| `check_twin.py` | Audits canonical inputs from 2 through `--limit` (default 5,000). Checks jump identities, local history counts, quadratic roots and reverse paths. The bound applies to the canonical input loop. |
| `verify_chain.py` | Verifies the supplied integer certificate for one input with 24 distinct prime jumps in (675, 1,350]. It reconstructs the jumps, checks the total loss of 24,180 and certifies both final neighbors as prime. The original search is unnecessary. |
| `check_endpoints.js` | Works backward from even centers with a composite neighbor through 8,000, or 200,000 with `--full`. Looks for a state that realizes the canonical starting equality. The cutoff applies to the final center. |
| `check_backward.py` | Tests 271,034 selected states with free clock and fuel. One state has 69 histories back to clock 2. None of those histories establishes a canonical input. |
| `verify_rational.py` | Enumerates candidate ratios and inverse paths in Part I. The default uses K = 10,000 and H = K². The `--quick` option uses K = 1,000. Both include a separate small direct check. |
| `check_extensions.py` | Compares forward and inverse enumeration, conditional probabilities, discriminants and mixed GCD identities in Parts M–O. |
| `check_barrier.py` | Tests the height barrier modulo 3 on synthetic states and on canonical inputs through 2,048. Sections 47–48 also require analytic estimates beyond this computation. |

## Clock identities and mixed jumps

| Program | Scope and options |
| --- | --- |
| `verify_budget.js` | Bounds the contribution of subtractions of size at most a threshold over a period of centers in Part F. The default covers every odd threshold from 9 to 21. Use `node verify_budget.js 9 15` for two rows. The model permits extra transitions, so its maximum is an upper bound. |
| `check_clocks.py` | Checks numerical coefficients, clock and neighbor identities, and the discrete moment recursion from Section 8. Uses canonical inputs and a wider class of local paths. |
| `check_cells.py` | Tests constants, coefficient identities, tree insertions, short-interval products and large factor pairs in Sections 10–11. The analytic identity has a numerical consistency check. |
| `check_lattice.py` | Tests lattice identities on canonical paths and an enlarged set of states, then counts square roots modulo composite numbers in Section 12. |
| `check_amplification.py` | Checks congruences in Sections 15–16 and constructs an input with 12 mixed jumps. Prints the jump indices and a SHA-256 digest of the unsigned big-endian input. |
| `check_surface.py` | Checks quadratic roots, phase identities, transitions after a prime jump and recovery of stopped records in the two-prime model of Sections 17–18. |
| `check_replay.py` | Checks pairs of transitions, resultants, linear forms, gaps and loss budgets. The default `--limit 1250` is the largest input. Very small limits may miss a required test case. |

## LCMs, phases and periodic paths

| Program | Scope and options |
| --- | --- |
| `check_triples.py` | Examines the finite exceptions for three distinct odd primes. For selected triples it searches all pairs of starting residues. |
| `check_powers.py` | Tests three prime bases with powers in Part X. The relaxed tree has maximum length 12 among 108,128 triples. A branch of the relaxed tree need not be attainable. |
| `check_phases.py` | Enumerates histories and bounds truncated sums. The default `--limit 80` caps total loss and `--primes 50000` cuts off the Euler product. Use `--limit 108` for the larger recorded counts. Allowed limits are 0–160 and the prime cutoff must be at least 1,010. |
| `check_lcm.py` | Checks projected events, stops and local weights in Sections 26–30. The option `--weights` also bounds normalized sums at successive LCM thresholds through 1,000. |
| `check_levels.py` | Checks initial clock classes, lifting modulo prime cubes and residue pair counts in Sections 32, 33 and 35. This is separate from the JavaScript cycle searches. |
| `check_cycle_crt.py` | Tests the number of levels D by solving congruences directly. Accepts one positional value among 8, 12, 13, 14 and 15. The default is 14. |
| `check_cycles.js` | Earlier pairwise GCD search. The default covers two level bounds and a polynomial bound of 16. The option `--full` adds the polynomial bound of 22. |
| `check_levels_fast.js` | Optimized search for Section 42. The default checks K = 16 and 20. The option `--full` adds 22, 24, 26 and 28 and may take hours. |
| `check_levels_reference.js` | Compares a separate pairwise GCD implementation with the optimized search for K = 8, 10, 13, 14 and 16. The comparison includes branch counts. |
| `check_tilt.py` | Tests the transfer argument in small finite models, including lifts at divisors of the modulus, grouped weights and quadratic congruences near divisors. |

### Reading the cycle counts

The highest completed bound in the notes is K = 28. The recorded row for `node check_levels_fast.js --full` is

| K | T | Seeds | Initial pairs | Raw continuations | Retained | Last clock | Survivors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 28 | 1,360 | 709 | 34,799 | 53,902,880,705 | 47,821,373,724 | 584 | 0 |

The search tests a necessary condition on periodic projected paths. Together with the reduction in Section 42, zero survivors excludes J ≤ 28 and gives J ≥ 29 for the cycles under consideration. A surviving branch alone would not prove the existence of a cycle. The unfinished K = 30 computation contributes no bound. The independent small searches do not repeat the K = 28 enumeration.

## Sieve weights and modular sums

| Program | Scope and options |
| --- | --- |
| `check_sieve.py` | Bounds the dimension-two sieve functions and weighted integrals in Part G using outward rounding. Checks that two scores are below 8 and 5, respectively. |
| `check_roots.py` | Tests changes of coordinates, phases of quadratic roots and products of centered indicators in Part Z. |
| `check_linear.py` | Constructs bounds for the linear sieve functions and verifies a positive margin for three parameter sets in Part Z. |
| `check_pairs.py` | Compares lower bounds with upper bounds for the two neighbors in Section 8, using the function tables from `check_linear.py`. |
| `check_gain.py` | Checks the rational inequalities and weighted mass calculation in Section 37. The dimension-two sieve parameters are external inputs. |
| `check_vdc.py` | Tests modular differencing, parameter margins, pole residues and regrouping by permutations in Sections 40–41. |

The dimension-two constants used in these calculations come from the [Booker–Browning table](https://arxiv.org/src/1511.00601v3/anc/dhr.html), cited in the notes. Bounds computed using that table depend on the stated input intervals.

## Earlier archive and scope of verification

The notes also report two checks of previously supplied materials. An earlier certificate concerns a separate 304-digit input with 259 jumps. The earlier census covered 29,016,063 inputs and reported 7,546,979 satisfying three conditions. Its stored totals were checked for consistency. The individual trajectories were not all recomputed. Neither check is needed to run the programs listed here.

The counts above describe finite data. The arithmetic implications in `TwinReduction.lean` have their own hypotheses. In particular, a successful run of these programs does not establish the frequency of small LCMs on the required long interval.
