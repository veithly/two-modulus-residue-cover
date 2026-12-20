# two-modulus-residue-cover

Exact, dependency-free JavaScript for selecting residue classes from two distinct moduli. The uniform solver works with arbitrarily large BigInt moduli without scanning a period or allocating one entry per residue. This is a CommonJS library, not a CLI; it does not use the file system, network, or subprocesses.

```js
const { maxUniformCoverage, expandUniformWitness, maxWeightedCoverage } =
  require('two-modulus-residue-cover');

const u = maxUniformCoverage(4n, 6n, 3n, 2n);
// u.covered === 11n out of the 12n residues in the least common period.
const phases = expandUniformWitness(u);

const weighted = maxWeightedCoverage(2, 3, 1, 1, [4n, 2n, 0n, 0n, 2n, 4n]);
// weighted.covered === 10n; weighted.phases is an exact maximizing witness.
```

## Uniform API

`maxUniformCoverage(a, b, quotaA, quotaB, options?)` accepts positive, distinct moduli and nonnegative quotas, as BigInt or safe integer Number. Use a common multiple of the moduli as `options.period` for a scaled count; the default is their LCM. The return value includes `covered`, `coveredInLeastPeriod`, `intersectionInLeastPeriod`, `period`, `M` (the LCM), `g` (the gcd), and `compact`, the optimal phase plan.

Each `compact` entry gives a modulus, its number of full gcd classes, a count within the next partial class, and a direction. Number the gcd classes from 0 to `g-1`. Pack the first modulus from the low end, and the second from the high end. Within gcd class `j`, taking `n` phases means taking `j + g*i` for `0 <= i < n`. `expandUniformWitness(result, maxOutput?)` materializes `[modulus, residue]` BigInt pairs; its default cap is 100,000 phase pairs. The compact result remains available even if expansion would exceed the cap. The uniform solver uses Euclidean gcd and a fixed number of subsequent BigInt operations. It never loops through the gcd classes or the complete period.

### Quotas and formula

`mode` is `'atMost'` (default) or `'exact'`. Phases are distinct within each modulus by default. An impossible exact distinct quota throws. Exact mode with `distinct: false` fills surplus requests by repeating an already selected phase; repetitions never add coverage. Overlap between the two phase families is allowed. Equal moduli should be combined into one local phase budget instead.

Let `A=a/g`, `B=b/g`, with effective distinct budgets `k=u*A+r`, `h=v*B+s`. The maximum in the least period is `k*B + h*A - I`, using the following exact forced intersection:

| Condition | I |
|---|---:|
| `u+v <= g-2` | `0` |
| `u+v == g-1` | `r*s` |
| `u+v >= g` | `(u+v-g)*A*B + r*B + s*A` |

The reason is that each gcd class is a complete row-by-column grid. For fixed counts of the second family, moving first-family phases into the least occupied classes never hurts. Then moving second-family phases into the least occupied classes of the first family gives the opposite packing. Full coverage is possible exactly when `u+v >= g`.

## Optional weighted API

`maxWeightedCoverage(a, b, quotaA, quotaB, weights, options?)` accepts a dense array of nonnegative BigInt weights or safe integer Number weights, indexed by residue in one least period. It returns `{ covered, phases, examined, enumeratedModulus }`. Aggregate a finite multiset into this array before calling; the weighted routine does not accept an arbitrary extended period.

It enumerates subsets on the side with fewer possible choices, then chooses the largest remaining column or row weights for each candidate. This is exact, but combinatorial. At default limits it rejects a period above 200,000 (`maxLeaves`), more than 100,000 enumerated subsets (`maxEnumerations`), an estimated work bound above 40,000,000 (`maxWork`), or more than 200,000 witness pairs (`maxOutput`). The estimate is subset count times `(least period + columns * (ceil(log2(columns)) + 2))`; it is a search guard, not a timing guarantee. Exceeding a limit throws `RangeError` rather than returning an approximation. Integer additions and comparisons are on BigInt; cost also depends on the bit size of the weights.

Knowing only row and column totals does not determine the weighted answer. Two 2-by-3 matrices, `[[2,2,2],[2,2,2]]` and `[[4,2,0],[0,2,4]]`, have identical marginals but different optima (8 and 10) with one phase per modulus.

The included `node:test` suite uses independent literal phase-subset oracles, exhaustive and seeded cases, witness checks, quota controls, and large integer cases. No additional packages are required.

MIT licensed.
