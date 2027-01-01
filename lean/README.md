# Lean 4 verification

Use Lean 4.33.1 and mathlib v4.33.1 at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The proofs are standalone modules. The three definitions adapted in [ContactPairs](ContactPairs.lean) use the unordered-pair and separation conventions in Google DeepMind's Formal Conjectures. See the attribution in that file and [the license](APACHE-2.0.txt).

## Main declarations

All names in the table have prefix `Contact.`. The [umbrella module](ContactMain.lean) imports the proofs of these declarations.

| Declaration | Scope |
|---|---|
| `pairMaximum_eq` | Identifies the unordered-pair maximum with the real-valued extremum in the proofs. |
| `two_sided_missing` | Finite inequalities from diagonal scaling and the odd prime construction. |
| `Sparse.two_moments_deficit` | Finite centred moment inequality after trimming large rows. |
| `Projected.uniform_upper` | Projected construction giving the dyadic upper bound on the deficit. |
| `Sparse.phase_comparison` | Two-sided comparison, with constants and size hypotheses explicit. |
| `almost_all_contacts` | Equivalence between contact fraction tending to one and the ratio of the squared size to the cubed dimension tending to zero, for arbitrary sequences. |
| `prime_cube_asymptotic`, `gap_from_primes` | The prime-cube case and the general first sharp asymptotic with the prime approximation explicitly supplied in the latter theorem. |
| `coefficient_eq`, `asymptotic`, `contact_estimate_sharp`, `effective_interval_sharp` | Fixed-dimension leading coefficient, convergence, bounds and the finite enclosure. |

The formal scope excludes the remaining sharp asymptotic deductions, the general construction over arbitrary prime powers, the angular estimate, the local allocation theorem, the binary selection theorem, the algebraic-curve argument and quantifier elimination. See the final section of the manuscript for the division between formal and written proofs.

## Reproduction

Start in a prepared mathlib checkout at the version above, with its dependencies and build cache. Set `PROOFS` to the absolute path of this directory in a clean copy. The following POSIX commands use that checkout's toolchain and module search path.

```sh
set -eu
bin="$(lean --print-prefix)/bin"
export LEAN_PATH="$PROOFS:$(lake env printenv LEAN_PATH)"
cd "$PROOFS"
for name in \
    ContactBasic ContactFinite ContactVolWindow ContactWindow \
    ContactBulk ContactCatalog ContactPowers ContactPrograms \
    ContactSurface ContactPairs ContactTranslate ContactUpper \
    ContactLine ContactEstimate ContactCapCore ContactCaps \
    ContactCapWindow ContactSharpWindow ContactBalance ContactThreshold \
    ContactMoments ContactTrace ContactSupport ContactGaps \
    ContactSpectralMoments ContactSpectralGeometry ContactSpectralInertia ContactSpectralConstraints \
    ContactSpectralBound ContactSpectral ContactConic ContactWords \
    ContactWeights ContactSimplex ContactEmbed ContactDelete \
    ContactOvoid ContactMissing ContactRoot ContactComparison \
    ContactMid ContactSqueeze ContactAsymptotic ContactQuadratic \
    ContactProjFiber ContactProjEmbed ContactProjWeight ContactProjCount \
    ContactProjBound ContactProjField ContactProjBinary ContactDyadic \
    ContactUniformUpper ContactCenter ContactSparse ContactRowEstimate \
    ContactCubeSum ContactTrim ContactTwoMoments ContactPhase \
    ContactComparisonAll ContactShort ContactOrder ContactLimit \
    ContactMain
do
    "$bin/lean" -j3 -R . --trust=0 -o "$name.olean" "$name.lean"
done
"$bin/lean" -j3 -R . --trust=0 ContactAudit.lean
"$bin/leanchecker" --fresh ContactMain
```

The local runs used the equivalent Windows commands with an absolute module search path, two fresh build directories and the same source hashes. Both compiled all 65 proof modules without warnings, checked the 281 declarations listed in [ContactAudit](ContactAudit.lean) and passed `leanchecker --fresh ContactMain`. Every reported axiom set was a subset of `propext`, `Classical.choice` and `Quot.sound`. No external mathematical axiom is declared. The kernel replay can take substantially longer than compilation.
