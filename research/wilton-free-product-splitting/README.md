# Free-product splittings under Wilton’s subgroup hypothesis

Let $G$ be infinite, with every infinite-index subgroup free. Lean shows that $G$ is torsion-free and that it is free whenever it splits as a free product of at least two nontrivial groups. The formal statement covers an indexed family of factors and the binary free product. The classification of general groups satisfying the frozen hypotheses remains open. [Wilton, Question 0.1](https://arxiv.org/pdf/2406.02121v3#page=1) · [Frozen target](../../lean/targets/proposition/Target.lean) · [Topic discussion](https://github.com/lean4human/L4H-20261217-084906-D24A-FreeInfiniteIndexSubgroupsAndSurfaces/issues/2)

A nonidentity torsion element would generate a finite cyclic subgroup. In an infinite group this subgroup has infinite index, so the hypothesis makes it free. Free groups are torsion-free, which rules out that element.

In a free product, each factor embeds. Since the ambient group is torsion-free, a nontrivial factor is infinite. For a given factor, the projection onto any other factor kills the given factor and maps onto an infinite group. The kernel therefore has infinite index, as does the factor it contains. All factors are consequently free, and Mathlib’s free-product theorem makes the ambient group free.

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From here, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean` and then run `lean --trust=0 -DwarningAsError=true FreeProductReduction.lean`. All three declarations depend on `propext`, `Classical.choice` and `Quot.sound`. The original research files are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

## Integer characters of the frozen surface groups

Lean verifies that every group satisfying the frozen `surfaceGroup` predicate admits a surjective homomorphism to the infinite cyclic group. For the orientable presentation all generators can be sent to 1 in additive integer notation. Each commutator then vanishes. For the nonorientable presentation send the first two generators to 1 and −1, and all others to zero. The sum of the doubled generator values vanishes, so the map respects the relation. In both cases one generator maps to 1, proving surjectivity.

This checks the surface exclusion in AlyciaBHZ’s central-quotient argument, including orientable genus one and nonorientable genus two. The cocycle existence and the general Wilton question remain open. [Central-quotient argument](https://github.com/lean4human/L4H-20261217-084906-D24A-FreeInfiniteIndexSubgroupsAndSurfaces/issues/2#issuecomment-7877351737)

Lean 4.35.0 checked `SurfaceCharacters.lean` against the frozen target with pinned Mathlib, trust level zero and warnings treated as errors. Original code and explanation are offered under CC BY 4.0.

## The primitive relation in a cyclic lift

When a section of a central extension multiplies with an integer cocycle, the power of a lifted element accumulates the cocycle along the successive powers downstairs. If the downstairs element has order $m$, its $m$th power upstairs is the power $a$ of the central generator, where $a$ is that cocycle sum. Lean verifies both identities. [AlyciaBHZ’s comparison and cocycle condition](https://github.com/lean4human/L4H-20261217-084906-D24A-FreeInfiniteIndexSubgroupsAndSurfaces/issues/2#issuecomment-7877351737)

Lean also verifies that when $a$ and $m$ are coprime, the additive presentation with relation vector $(m,-a)$ is isomorphic to the integers. The map sends $(x,y)$ to $ax+my$. Bézout gives surjectivity and proves that every element of the kernel is an integer multiple of the relation vector. This checks the coprime cyclic-lift calculation. Existence of a quotient and cocycle satisfying the global conditions remains open.

Codex with GPT-6 checked the source with Lean 4.35.0, pinned Mathlib, `--trust=0` and warnings treated as errors. The added code and explanation are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
