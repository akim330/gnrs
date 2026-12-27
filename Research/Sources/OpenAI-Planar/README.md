# Planar preprint sources for the GNRS review

These are the ten unmodified files in [build/sections](build/sections)
from OpenAI, *Planar Graph Metrics Embed into L₁ with Constant Distortion*,
September 23, 2026. The [upstream directory](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/build/sections)
is pinned to commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
The [Apache License 2.0](LICENSE) is copied from the root of that revision.
This is source material for checking [Appendix A of the GNRS article](../../../preprints/The-GNRS-conjecture-via-prescribed-heights-December-27-2026/build/main.tex).
The preprint's build driver, figures and bibliography are outside this snapshot.

## Reading guide

The first three rows correspond to the three inputs in §3.1. The remaining
rows locate the steps used to derive the comparison on a whole ball.
The comparison and the bound on the union of drops are arguments of the
GNRS article.

| What to check | Pinned source |
| --- | --- |
| Column metric, geodesics and ascending paths from the chosen root | [geometry.tex, 13–145](build/sections/geometry.tex#L13-L145) |
| Label distribution, rebasing, nesting and component refinement | [sets.tex, 20–91](build/sections/sets.tex#L20-L91) and [112–190](build/sections/sets.tex#L112-L190) |
| The sum of the two systems gives at least $pb/(8m)$ times distance before averaging them with equal weights | [assembly.tex, 224–269](build/sections/assembly.tex#L224-L269) |
| Constants, eligibility and units | [scale-setup.tex, 30–138](build/sections/scale-setup.tex#L30-L138) |
| Interpolation and the main update | [interpolation.tex, 21–41](build/sections/interpolation.tex#L21-L41) and [222–234](build/sections/interpolation.tex#L222-L234), [main-packing.tex, 24–137](build/sections/main-packing.tex#L24-L137) |
| Eligible seeds and secondary clipping | [main-packing.tex, 236–243](build/sections/main-packing.tex#L236-L243) and [300–317](build/sections/main-packing.tex#L300-L317), [secondary.tex, 24–140](build/sections/secondary.tex#L24-L140) |
| Transverse field, increment support and scale spacing | [ordered.tex, 385–406](build/sections/ordered.tex#L385-L406), [secondary.tex, 175–222](build/sections/secondary.tex#L175-L222), [assembly.tex, 187–197](build/sections/assembly.tex#L187-L197) |

## Verify the snapshot offline

Run the following at the repository root on a commit containing the snapshot.

```sh
git rev-parse HEAD:Research/Sources/OpenAI-Planar/build/sections
```

The result should equal the upstream Git tree ID
`5c340a90c6d96f2edd1c9a05533a37809f9e3a6f`. This checks all filenames, modes and file
contents together. It does not certify the mathematical claims.
