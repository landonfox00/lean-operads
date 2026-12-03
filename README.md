# A Lean 4 operad library

Mathlib has **no operad theory** — as of master `b87b4e8924` (2026-08-30) the string "operad"
occurs exactly twice in the whole library, both times in a bibliography entry. Five earlier
attempts to add operads were opened and closed (mathlib4 #20133, #20134, #20138, #20141, #23459),
with maintainers noting that "operads will be a challenge to get working in the right generality."

This library is not part of Mathlib, so it is free to make a definite choice and build on it.

## Build

Toolchain `leanprover/lean4:v4.37.0-rc1`, pinned in `lean-toolchain`; Mathlib is pinned to a commit
of its master branch (2026-11-30) in `lakefile.toml`.

```bash
lake exe cache get
lake build
```

`Audit.lean` is not part of the library target; run it separately to reproduce the axiom audit.

Continuous integration (`.github/workflows`): every push to `main` and every pull request builds
with warnings as errors, runs Mathlib's environment linters (`lake exe runLinter Operad`), checks
line lengths and the absence of `sorry`, and runs the axiom audit; `mathlib-master.yml` builds
weekly against Mathlib master and opens an issue labeled `mathlib-master` when that build fails;
`docs.yml` builds the API documentation with doc-gen4 and publishes it on GitHub Pages, at
<https://landonfox00.github.io/lean-operads/docs/> (in a fork, enable Pages with "GitHub Actions" as
its source).

## The design decision that makes this tractable

The textbook partial composition is

    ∘ᵢ : P m ⊗ P n → P (m + n - 1),    i : Fin m

Formalising it directly means truncated subtraction plus heavy `Fin` bookkeeping to track how
slot indices shift after a composition. That bookkeeping is what makes operads unpleasant to
formalise, and the closed mathlib PRs went this way (`Fin.hAdd : Fin n → Fin m → Fin (n+m-1)`,
`PermFinPadAt`, ...).

Here the slot is instead recorded **positionally in the arity**. An operation with a
distinguished input slot has type `P (a + 1 + b)` — `a` inputs before the slot, `b` after — and

    comp a b : P (a + 1 + b) →ₗ[R] P n →ₗ[R] P (a + n + b)

Three consequences:

* **no subtraction anywhere;**
* the **right unit law is definitional** (`n = 1` returns `P (a + 1 + b)` on the nose);
* **every coherence condition is a pure `Nat` identity**, discharged by `omega`. There is no `Fin`
  index arithmetic at all — including in parallel associativity, normally the worst part, which
  here is just rearranging `a + n + b + p + c`.

The cost is that `a` and `b` must be *explicit* arguments: from `α : P 3` alone Lean cannot tell
whether the slot sits at position 0, 1 or 2. `Operad.compFin` bridges back to the familiar
`Fin`-indexed form for users.

## Status

About 191,000 lines in 374 modules, **`sorry`-free**. `Audit.lean` runs `#print axioms` on 2,999
declarations and confirms every one rests only on Lean's three standard axioms — `propext`,
`Quot.sound`, and (wherever mathlib's multilinear machinery is involved) `Classical.choice`. Never
`sorryAx`. `AxiomSweep.lean` checks the same for every constant of every `Operad` module, about
28,000 of them with auxiliary ones, and CI runs both.

| Item | Where | Status |
|---|---|---|
| `reindex` transport along arity equalities, + simp API | `Basic.lean` | proved |
| `NSOperad` class (unit, both associativities) | `Basic.lean` | defined |
| Bilinearity consequences (`comp_add/smul/zero_*`) | `Basic.lean` | proved |
| `Ass`, the associative operad | `Basic.lean` | **all four axioms proved** |
| `compFin`, `Fin`-indexed composition + bridge, linearity | `Constructions.lean` | proved |
| `NSOperadHom`, `ext`, identity, composition | `Constructions.lean` | proved |
| `End R V`, the endomorphism operad | `Endomorphism.lean` | **all four axioms proved** |
| `Algebra`, `act`, `self`, `comap` | `Algebra.lean` | proved |
| `star` (`⋆`), bilinearity, both unit laws | `Total.lean` | proved |
| `bracket`, antisymmetry, `[α,α] = 0`, biadditivity | `Total.lean` | proved |
| **Algebras over `Ass` are associative algebras** | `AssAlgebra.lean` | **proved** |
| `Suboperad`, inherits all four axioms; inclusion morphism | `Suboperad.lean` | proved |
| `compFin_assoc_seq` — sequential associativity in `∘ᵢ` form | `Associativity.lean` | proved |
| `compFin_assoc_par` — parallel associativity in `∘ᵢ` form | `Associativity.lean` | proved |
| `compFin` distributes over `Finset.sum`; both bracketings as double sums | `PreLie.lean` | proved |
| `star_star_left_split` — the associator equals `disjointPart` | `PreLie.lean` | **proved** |
| `disjointPart_symm` — `disjointPart` is symmetric in `β, γ` | `PreLie.lean` | **proved** |
| **`star_assoc_symm` — the pre-Lie identity** | `PreLie.lean` | **proved** |
| `Tot`, the total space `⨁ k, P (k+1)`, as a graded ring | `TotalSpace.lean` | proved |
| **`RightPreLieRing (Tot R P)`** — a mathlib instance | `TotalSpace.lean` | **proved** |
| **`jacobi` — the commutator is a Lie bracket** | `TotalSpace.lean` | **proved** |
| **`LieRing` and `LieAlgebra R` on `Tot R P`** — mathlib instances | `TotalSpace.lean` | **proved** |
| `Gerstenhaber R V` — the bracket on `End R V` | `TotalSpace.lean` | proved |
| Planar trees and forests, grafting, arity of a graft | `Tree.lean` | proved |
| The four operad laws for grafting, at tree level | `Tree.lean` | **proved** |
| **`NSOperad R (Free R E)`** — the operad of planar trees | `Free.lean` | **proved** |
| `sstar` — the signed circle product of the suspension | `DG.lean` | proved |
| **`maurerCartan_iff` — `Θ ⋆ₛ Θ = 0` is associativity** | `DG.lean` | **proved** |
| `ass_maurerCartan` — `Ass` solves Maurer–Cartan | `DG.lean` | proved |
| **`sstar_assoc_symm` — the graded pre-Lie identity** | `GradedPreLie.lean` | **proved** |
| `disjointPartS_symm` — the signed disjoint part | `GradedPreLie.lean` | proved |
| `TotS`, the signed total space | `TotalSpaceS.lean` | proved |
| **`jacobiS` — the graded Jacobi identity** | `TotalSpaceS.lean` | **proved** |
| `associator_self_one` — the associator with two equal odd arguments vanishes, over any commutative ring (`sstar_sstar_self_one`) | `TotalSpaceS.lean`, `GradedPreLie.lean` | proved |
| **`dsq_eq_zero` — `d² = 0`, over any commutative ring** | `TotalSpaceS.lean` | **proved** |
| `dLin`, cocycles, coboundaries, `cohomology` | `Cohomology.lean` | proved |
| `NSOperadHom.app_sstar`, `app_gbracket` — morphisms preserve `⋆ₛ` and the bracket | `DGHom.lean` | proved |
| **`TConv.eval_gbracket_gbracket_eq_zero` — twisting at a Koszul-dual Maurer–Cartan element squares to zero on the Koszul dual** | `KoszulTwist.lean` | **proved** |
| `TConv.eval_gbracket_congr` — the bracket respects agreement on a slice-closed collection | `KoszulTwist.lean` | proved |
| `BTree.mirror`, `OfArity.mirrorEquiv` — mirror images of planar trees; the named trees of arity three and four | `Mirror.lean` | proved |
| `substF`, `extend` — total composition, tree evaluation | `TotalComp.lean` | proved |
| **`extend_corolla` — evaluation returns the generator** | `TotalComp.lean` | **proved** |
| `genOf`; **`Mag`, the magmatic operad** | `Magmatic.lean` | **proved** |
| `OperadIdeal`, `Quot`, **the quotient is an operad** | `Ideal.lean` | **proved** |
| `generated` — the ideal generated by relations | `Ideal.lean` | proved |
| **`AssPres` — associativity by a presentation** | `Magmatic.lean` | **proved** |
| `Species`, the `Σₙ`-actions via functoriality | `Species.lean` | proved |
| **`endSpecies`; its arity `n` is `End`'s** | `Species.lean` | **proved** |
| `unitSpecies` — the unit for the substitution product | `Species.lean` | defined |
| `partMap` — partitions transport along bijections, functorially | `Partition.lean` | proved |
| `NSCooperad`, dualising the positional convention; `Ass` as a cooperad | `Cooperad.lean` | **proved** |
| **`NSOperad.dualCooperad` — the linear dual of a non-symmetric operad with finite free components is a cooperad**, the decomposition being the transpose of partial composition (`NSOperad.dualDistrib_decompD`); morphisms of cooperads (`NSCooperadHom`) and the transpose of a morphism of operads (`NSOperadHom.dual`) | `DualCooperad.lean`, `CooperadTranspose.lean` | **proved** |
| **The Koszul dual cooperad of planar binary quadratic data, in every arity**: the cooperad of chains on planar binary trees, whose decomposition ungrafts (`TConv.TreeCoop`, `TConv.chainEquiv`, `TConv.decomp_chainEquiv`); over a field, the subcooperad of a slice-closed collection `C`, the dual of the convolution operad `HomOp C`, with components `C(n)` (`TConv.SubCoop`, `TConv.SubCoop.incl`, `TConv.SubCoop.equiv`, `TConv.SubCoop.map_incl_decomp`) and `C(n)* ≅ HomOp C (n)` (`TConv.SubCoop.dualEquiv`); **`P^¡`** (`TConv.KoszulCoop`), with `P^¡(n)` the chains `koszulDual Rel n`: the functions on the generators in arity two, the relations in arity three, the chains with all slices relations in arity four (`TConv.KoszulCoop.equiv`, `equivGen`, `equivThree`, `mem_range_chain_four_iff`); **duality `P^¡(n)* ≅ P^!(n)`** (`TConv.KoszulCoop.dualEquiv`); **the Koszul dual operad `P^!` is the operad of cochains modulo the ideal generated by the orthogonal relations** (`TConv.ann_koszulDual_eq_generated`), and a chain is in the Koszul dual exactly when that ideal vanishes on it (`TConv.mem_koszulDual_iff_forall_generated`) | `KoszulDualCooperad.lean` | **proved** |
| **`Presentation`** — operads by generators and relations | `Presentation.lean` | **proved** |
| `Presentation.lift`, `lift_gen`, `hom_ext` — its universal property | `Presentation.lean` | **proved** |
| `assPresToAssOfRep_eq` — the API reproduces the hand-built comparison map | `Presentation.lean` | **proved** |
| **`Conv R C P`** — the convolution algebra of a cooperad into an operad | `Convolution.lean` | defined |
| `Conv.star` (`⋆c`), bilinearity in both arguments | `Convolution.lean` | **proved** |
| `Conv.bracket`, antisymmetry, `[f,f] = 0`, biadditivity | `Convolution.lean` | proved |
| `Conv.convTerm_ass` — the encoding check, in closed form | `Convolution.lean` | **proved** |
| **`Conv.star_assoc_symm` — the pre-Lie identity for `⋆c`** | `ConvolutionPreLie.lean` | **proved** |
| `nested_term`, `parallel_term` — the two associativities, termwise | `ConvolutionPreLie.lean` | proved |
| **`ConvAlg`: `RightPreLieRing`, `RightPreLieAlgebra`, `LieRing`, `LieAlgebra R`** | `ConvolutionPreLie.lean` | **proved** |
| `RightPreLieRing.toLieRing`, `toLieAlgebra` — any right pre-Lie ring is Lie | `PreLieLie.lean` | proved |
| **`Perm`**, Chapoton's operad, `Perm R n = Fin n → R` | `Perm.lean` | **all four axioms proved** |
| **`SymOperad`** — symmetric operads by partial composition over finite types | `Sym.lean` | defined |
| `seqEquiv`, `parEquiv`, `compEquiv`, the unit equivalences | `Sym.lean` | defined |
| `SymOperadHom`, `ext`, identity, composition | `Sym.lean` | proved |
| **`Sym.Com`, `Sym.Perm`** as symmetric operads; `Perm.sumHom : Perm → Com` | `Sym.lean` | **all axioms proved** |
| `insertEquiv` — the positional order of a composite's inputs | `SymNS.lean` | proved |
| **`instNSOperadToNS`** — the underlying non-symmetric operad `n ↦ P (Fin n)` | `SymNS.lean` | **all four axioms proved** |
| `SymOperadHom.toNS` — morphisms restrict | `SymNS.lean` | proved |
| `Sym.Perm.toNSHom` — the restriction of symmetric `Perm` is the planar `Perm` | `SymNS.lean` | **proved** |
| **`Sym.Ass`** — the symmetric associative operad, the linearization of the set operad of linear orders | `SymAss.lean` | **all axioms proved** |
| `Sym.Ass.toCom` — the augmentation `Ass → Com` | `SymAss.lean` | proved |
| `Sym.Ass.ofNS` — the planar `Ass` as the standard orders inside the underlying planar operad of `Ass` | `SymAss.lean` | **proved** |
| **`SymOperadIdeal.Quot` — the quotient of a symmetric operad by an ideal is a symmetric operad** | `SymQuot.lean` | **proved** |
| `SymOperadIdeal.liftHom`, `liftHom_unique` — its universal property; `mem_ker_projHom` | `SymQuot.lean` | proved |
| `SymOperadHom.kerLift`, `kerLift_injective`, `kerLift_bijective` — the first isomorphism theorem | `SymQuot.lean` | proved |
| `SymOperadIdeal.span` — the ideal generated by relators, `span_le`; **`presHomEquiv`, `presLinHomEquiv`** — the universal property of an operad presented by relators (on a linearized set presentation: generators, set relations, linear relators) | `SymPresentation.lean` | **proved** |
| **`TConv.IsSymm` — symmetric cochains on binary trees** (the symmetric convolution algebra, in planar representatives: equivariance under swaps at vertices with the sign `-(-1)^(a b)`); `isSymm_two_iff` — in weight one, the equivariant generator data | `SymTreeConv.lean` | defined, proved |
| **`TConv.isSymm_sstar`, `isSymm_gbracket` — symmetric cochains are closed under `⋆ₛ` and the bracket**, so they form a graded sub-pre-Lie algebra (graded pre-Lie and Jacobi inherited); `sstar_apply_paths` — the product as a sum over the vertices and leaves of a tree | `SymTreeConv.lean` | **proved** |
| `gbracket_gbracket_eq` — the twisting identity `⁅T, ⁅T, x⁆⁆ = ⁅T ⋆ₛ T, x⁆`, over any commutative ring; `OperadIdeal.sstar_mem_*`, `gbracket_mem_*` — coefficients in an ideal; `SymOperadIdeal.toNS` | `SymTreeConv.lean` | **proved** |
| **`Reg N` — the symmetrization of a planar set operad** (a linear order on the inputs and a planar operation of that arity), a set operad; **`Reg.homEquiv` — left adjoint to the underlying planar operad**; `Reg.hadamardIso` — `LinOrd ×_H S ≅ Reg (toNSSet S)` (regular operads) | `Regular.lean` | **proved** |
| **`Reg.presIso` — the symmetrization of a planar presentation is presented by the same generators and relations** (`symRel`, `respects_symRel_iff`); `Reg.mapIso`, `SetOperadIso.ofBijective`, `trans`, `precompEquiv` | `Regular.lean` | **proved** |
| **`PDias.presIso`, `PTrias.presIso` — the planar operads of pointed inputs and of nonempty subsets are presented by `⊣`, `⊢` (`⊥`) and the five (eleven) relations of dialgebras (trialgebras)**, by right-comb normal forms; **`DiasSet.presIso`, `TriasSet.presIso` — Loday's and Loday–Ronco's presentations of `Dias` and `Trias`**; `Dias.homEquiv`, `Trias.homEquiv` — morphisms out of them are dialgebra (trialgebra) data | `DiasTrias.lean` | **proved** |
| **`PermElt` — a permutative binary element** (`ν(ν(x, y), z) = ν(x, ν(y, z)) = ν(x, ν(z, y))`) and its adjoining calculus (`adj_perm`, `adjN`, `bin_nu_adjN`); **`PointedSet.homEquiv`, `Perm.homEquiv` — the presentation of `Perm`**: morphisms out of it are permutative elements | `PermPres.lean` | **proved** |
| **`AssSet.presIso`, `Ass.homEquiv` — the presentation of the (non-unital) associative operad** by one binary operation and associativity, as a regular operad (`PAss.presIso`) | `AssPres.lean` | **proved** |
| **`NonemptySubset.presIso`, `ComTrias.homEquiv` — Vallette's presentation of `ComTrias`** by `⊥` commutative, `⊣`, and the relations of commutative trialgebras, through normal forms `⊣(⊥_S, ⊥_{A∖S})` (`ComTriasData.lift`, `psi_comp`) | `ComTriasPres.lean` | **proved** |
| **Algebras over presented operads**: `Com.algebraEquiv`, `Perm.algebraEquiv`, `Ass.algebraEquiv`, `Dias.algebraEquiv`, `Trias.algebraEquiv` — algebras are commutative associative, permutative, associative algebras, dialgebras, trialgebras, commutative trialgebras (`ComAlg`, `PermAlg`, `AssAlg`, `DiAlg`, `TriAlg`, `ComTriAlg`; `ComTrias.algebraEquiv`); binary composites in the endomorphism operad (`EndOp.ap_bin`, `leftComb_eq_rightComb_iff`) | `Algebras.lean` | **proved** |
| **Binary quadratic operads**: `FreeBin R G`, the monomials `bin2`, `binL`, `binR` and their values `binHom_bin2`, `binHom_binL`, `binHom_binR`; `BinPres R r₂ r₃` and **`BinPres.algebraEquiv`** (algebras are binary operations killing the relators); **`Lie`, `PreLie`, `Leib`, `Zinb`, `Dend`, `Pois`** and their algebras (`Lie.algebraEquiv`, …, `Pois.algebraEquiv`: `LieAlg`, `PreLieAlg`, `LeibAlg`, `ZinbAlg`, `DendAlg`, `PoisAlg`) | `BinaryQuadratic.lean` | **proved** |
| **The free operad on binary generators**: planar binary trees under grafting are the free non-symmetric set operad (`BTree.OfArity.instNSSetOperad`, `BTree.OfArity.homEquiv`, values `BTree.evalArr`); **the free symmetric set operad on binary generators is the regular operad of planar trees**, `FreeBin.regIso : FreeSet (BinGen E) ≅ Reg (OfArity E)`; a basis of `FreeBin R G` in every arity (`FreeBin.basis`) and its dimension `n! · #trees` (`FreeBin.finrank_eq`) | `FreeBinary.lean` | **proved** |
| **Koszul duality of binary quadratic operads** (one or several generators, no relators of arity two, over a field): the basis of `12 \|G\|²` monomials of arity three (`basis3`); the relations of arity three are the span of the relabelled relators (`span_sub_three`); the Koszul pairing `pair3`, nondegenerate and equivariant up to the signature; the Koszul dual relations `dualRel` of complementary dimension (`finrank_dualRel`), **duality is an involution** (`dualRel_dualRel`, `dual_dual`); **the classical dualities `Ass^! = Ass`, `PreLie^! = Perm`, `Perm^! = PreLie`, `Leib^! = Zinb`, `Zinb^! = Leib`, `Dend^! = Dias`, `Dias^! = Dend`** (`BinAss.dual`, `PreLie.dual`, …, `BinDias.dual`); `BinAss`, `BinPerm`, `BinDias` and their algebras | `BinaryKoszul.lean`, `BinaryQuadratic.lean` | **proved** |
| **Koszul duality with commutative and anticommutative generators**: the relations of arity three of relators of arity two (`FreeBin.ideal3Of`) and the arity-three part of the ideal of relators of arities two and three (`FreeBin.span_sub_three_23`, `FreeBin.span_le_23`); the basis of monomials of arity two (`FreeBin.basis2`) and the signature twist (`FreeBin.twist2`); composites of monomials computed in the free model of labelled trees (`FreeBin.evalW_injective`, `FreeBin.comp_e0_bin2`, `FreeBin.comp_e1_bin2`); the Koszul dual `BinPres.dual23` (`FreeBin.dualRel23`), which without relators of arity two is that of `BinaryKoszul.lean` (`FreeBin.BinPres.dual23_empty`); **`Com^! = Lie` and `Lie^! = Com`** in characteristic other than two (`FreeBin.BinCom.dual`, `FreeBin.Lie.dual`, via the antisymmetrized associator `FreeBin.asym3` and the relations of `Com` as the vectors with coordinates summing to zero, `FreeBin.comRel3_eq_ker`) | `BinaryKoszulSym.lean` | **proved** |
| **Certificates in arity three**: integer combinations of monomials (`FreeBin.Cert3`, `FreeBin.Cert2`) with their values, relabellings, coordinates, Koszul pairing and composites (`FreeBin.Cert3.pair3_val`, `FreeBin.Cert2.comp0_val`); membership in a span of relabelled generators, orthogonality to the relations of arity three, and lower bounds on dimensions, each reduced to a computation checked by the kernel (`FreeBin.val_mem_of_cert`, `FreeBin.val_mem_dualRel23`, `FreeBin.le_finrank_of_cert`); **Koszul dual relations and presentations by certificate** (`FreeBin.dualRel23_eq_span_of_cert`, `FreeBin.dual23_span_eq_of_cert`) | `BinaryCert.lean` | **proved** |
| **`ComTrias^! = PostLie`** (Vallette): commutative trialgebras and post-Lie algebras as binary quadratic operads (`BinComTrias`, `PostLie`); in characteristic zero the Koszul dual relations of `ComTrias` are spanned by the signed sums of seven classes of monomials (`dualRel23_comTrias`), its Koszul dual is presented by the post-Lie relations with the bracket halved (`dual23_comTrias`, `BinComTrias.dual23_eq`) and **is isomorphic to `PostLie`** (`BinComTrias.dualIso`); for the leading forms, `x ⊣ (y ⊥ z) = 0`, the Koszul dual is the operad of a Lie bracket and a right pre-Lie product acting by derivations (`BinComTriasLead.dual23_eq`, `BinComTriasLead.dualIso`); renaming and rescaling generators of presented operads (`FreeBin.rename`, `FreeBin.BinPres.renameIso`) | `PostLie.lean` | **proved** |
| **`ComTrias` is `BinComTrias`**: the values of the monomials under a morphism out of the free operad on binary generators (`FreeBin.linHom_bin2`, `FreeBin.linHom_binL`, `FreeBin.linHom_binR`); the relators of `ComTrias` vanish exactly when the generator values satisfy the relations of commutative trialgebras (`BinComTrias.dataOfKills`, `BinComTrias.kills_of_data`), so **Vallette's `ComTrias R = Lin R NonemptySubset` is isomorphic to `BinComTrias R`** (`BinComTrias.isoComTrias`) and `ComTrias^! ≅ PostLie` is about it | `ComTriasBin.lean` | **proved** |
| **Infinitesimal deformations of a symmetric operad**: two-cochains `ω` and the deformed operad on pairs `x + εx'` (`Deformed`), **an operad exactly when `ω` is an `𝔖`-cocycle** (`Deformed.instSymOperad`, `Deformed.isCocycle_of_symOperad`); coboundaries of equivariant families, and **a cocycle is a coboundary exactly when `P → P_ω` lifts the identity** (`isCoboundary_iff_exists_lift`); derivations are the lifts `P → P[ε]` of the identity (`SymDerivation.liftEquiv`), the Euler and inner derivations with `ad_1 = -euler` (`ad_one`); transport along isomorphisms (`SymOperadIso.forall_isCoboundary`) | `Deformation.lean` | **proved** |
| **Derivations along a morphism** `f : F → P` (`SymDerivationAlong`), killing the unit (`SymDerivationAlong.app_one`); the lifts of `f` to a deformed operad `P_ω` form a torsor under them (`SymDerivationAlong.ofLifts`, `Deformed.liftAdd`), and **they are the lifts of `f` to `P[ε]`** (`SymDerivationAlong.liftEquiv`); out of a free operad, morphisms and **derivations along `f` are their values on the generators** (`FreeSet.linHom`, `Pres.lin_hom_ext`, `SymDerivationAlong.freeEquiv`), and `f` lifts to every `P_ω` (`Deformed.freeLift`) | `DerivationAlong.lean` | **proved** |
| **Formal deformations** of a symmetric operad (`FormalDeformation`: cochains `μ_k` making `Σ t^k μ_k` an operad structure on power series, `FormalDeformation.instSymOperad`); the obstruction to extending a trivialization by one order is a two-cocycle (`isCocycle_obstruction`, via `SymCochain.isCocycle_of_injective`) and is the coboundary of the next term exactly when it extends (`isMorAt_iff`); **rigidity**: if every two-cocycle is a coboundary, every formal deformation is trivial (`exists_trivialization`), by an isomorphism of operads with the trivial deformation (`exists_iso_trivial`) | `FormalDeformation.lean` | **proved** |
| **The bar construction of a shuffle operad and the criterion of Dotsenko and Khoroshkin**: bar trees (monomials with cut edges) and the bar differential of the free shuffle operad, **`d² = 0`** (`ShuffleBar.d_dTree`); the relators substituted at uncut edges span a subcomplex `J R` (`ShuffleBar.d_mem_J`), the kernel onto the bar construction of the presented operad; quadratic Gröbner bases (`LTree.IsGroebner`), the normal monomials as a complement of the ideal (`IsGroebner.isCompl`) and normal forms on any set of labels from any such complement (`LTree.nfOf`); **a shuffle operad with a quadratic Gröbner basis is Koszul**: its bar homology vanishes below the diagonal (`ShuffleBar.isKoszul`), for any Gröbner data — a complement by normal monomials and a level lowered by the relators led by leading windows (`ShuffleBar.GroebnerData`, `ShuffleBar.isKoszul_of_data`) — by components normalization (`ShuffleBar.Φ`), reduction modulo the relators (`ShuffleBar.reduce`) and a contracting homotopy for the leading part (`ShuffleBar.d₀_hTree_add`); instantiated for the commutative operad, whose relators are a quadratic Gröbner basis (`ComBin.isGroebner`), so it is Koszul (`ComBin.isKoszul`), and so is the operad of its Koszul dual relators (`ComBin.isKoszul_dualRel`); and for the associative operad, on the two generators `x₁x₂` and `x₂x₁`, whose relators — the kernel of the evaluation to words in arity three, spanned by the six left combs `e(f(-, -), -)` with `(e, f) ≠ (x₁x₂, x₂x₁)` minus the monomials with the same words (`AssBin.rel_eq_span`) — are a quadratic Gröbner basis (`AssBin.isGroebner`), the evaluation being injective on the normal monomials (`AssBin.ev_inj`), so it is Koszul (`AssBin.isKoszul`), and so is the operad of its Koszul dual relators (`AssBin.isKoszul_dualRel`); **the Koszul duals identified**: those of `Ass` are its relators rescaled by `x₂x₁ ↦ -x₂x₁`, so `Ass` is self-dual (`AssBin.dualRel_rel`, `AssBin.quotDualEquiv`), and those of `Com` are the multiples of the Jacobi relator (`ComBin.dualRel_rel`), presenting a Koszul operad of dimension `(n - 1)!` in arity `n ≥ 2` (`ComBin.isKoszul_jac`, `ComBin.finrank_quotient_jac`); in each arity the presented operads of `Com` and `Ass` are `K` and the span of the arrangements, of dimension `n!` (`ComBin.quotEquiv`, `AssBin.quotEquiv`, `AssBin.finrank_quotient`) | `ShuffleNormal.lean`, `ShuffleBar.lean`, `ShuffleKoszul.lean`, `ShuffleBinCom.lean`, `ShuffleBinAss.lean`, `ShuffleKoszulDuals.lean` | **proved** |
| **The Poisson operad is Koszul in both shuffle senses**: on the generators `x₁x₂` and `[x₁, x₂]` (`PoisShGen`), six rules (associativity twice, Jacobi, Leibniz three times) for the path order of `PoisDim.PW` (`PoisShGen.rules`, `PoisShGen.order`); the evaluation in the Kirillov–Kostant model vanishes on their ideal (`PoisShGen.ideal_le_ker`) and is injective on the normal monomials (`PoisShGen.eq_zero_of_evL`), by at most `\|A\|!` normal monomials (`PoisShGen.card_irr_le`) against `\|A\|!` independent values (`PoisShGen.factorial_le_finrank`); so the rules are a quadratic Gröbner basis (`PoisShGen.disjoint_normal`, `PoisShGen.res_amb`), with a PBW basis (`PoisShGen.basis`), the ideal is the kernel of the evaluation (`PoisShGen.ideal_eq_ker`), the quotient has dimension `n!` (`PoisShGen.finrank_eq_factorial`), and **`Pois` is Koszul** (`PoisShGen.isKoszul`); on the binary side the relators, the kernel of the evaluation in arity three, are spanned by the rules (`PoisBin.rel_eq_span`, `PoisBin.map_rel`), so **`PoisBin.isKoszul`**, `PoisBin.isKoszul_and`, `PoisBin.isKoszul_iff`, `PoisBin.finrank_quotient`; **`Pois` is self-dual up to exchanging the product and the bracket** (`PoisBin.dualRel_rel`, `PoisBin.quotDualEquiv`), the pairings of the relators with the exchanged ones checked by `decide` (`PoisBin.pairZ_swap`), and its dual relators are Koszul (`PoisBin.isKoszul_dualRel`), by **the invariance of Koszulness under relabelling the generators** (`ShuffleBar.isKoszul_relabel`; ideals and quotients: `LTree.map_relabelVec_idealOf`, `LTree.quotRelabelEquiv`) | `ShuffleAnyPois.lean`, `ShuffleBinPois.lean`, `ShuffleRelabel.lean` | **proved** |
| **From graded operads to symmetric and shuffle operads**: a graded operad without odd operations (`GrOperad.IsEven`) is a symmetric operad (`GrOperad.toSymOperad`); the even part of a graded operad is a graded suboperad (`GrOperad.evenSub`) and a symmetric operad (`GrOperad.EvenOp`), so a shuffle operad through `SymOperad.toShuffle`, functorially (`GrOperadHom.toEven`); free and presented graded operads on even generators are even (`FreeGrL.isEven`, `GrOperadIdeal.isEven_quot`, `Koszul.isEven_pres`), so `T(E)/(r)` is its even part (`Koszul.presEvenEquiv`) and a quotient of `T(E)` as a shuffle operad (`Koszul.presProjSh_surjective`). The comparison of `Koszul.IsKoszul` with the shuffle notions is made in steps 2b and 2c (`ShuffleBarSym.isKoszul_iff_shuffle`, below) | `GrShuffle.lean` | **proved** |
| **The free graded operad on even generators is the free operad in modules**: symmetric operads as graded operads concentrated in even parity (`SymGr`), morphisms between the two frameworks on even parts (`GrOperadHom.toSymOfEven`, `SymOperadHom.toGrEven`), and for an even graded linear species `E` inverse morphisms `T(E) ⇄ FreeL R E` from the two universal properties (`FreeGrL.toFreeL`, `FreeGrL.ofFreeL`, `FreeGrL.ofFreeL_toFreeL`, `FreeGrL.toFreeL_ofFreeL`), so `FreeGrL.freeLEquiv` in every arity and `FreeGrL.evenFreeLHom_bijective` | `GrFreeEven.lean` | **proved** |
| **The free operad on a linear species is the free shuffle operad on a basis** (step one of the symmetric–shuffle bridge): for a linear species `V` with a basis `b k` of each `V (Fin k)` indexed by `B k`, and no basis vectors in arity zero (`IsEmpty (B 0)`), mutually inverse morphisms of shuffle operads `Shuf (FreeL R V) ⇄ FreeSh R B` sending the generator of `b k β` to `genM β` (`FreeL.toFreeSh`, `FreeL.ofFreeSh`, `FreeL.toFreeSh_comp_ofFreeSh`, `FreeL.ofFreeSh_comp_toFreeSh`, `FreeL.toFreeSh_ι_basis`, `FreeL.ofFreeSh_genM`), through the operad presented by the basis (`FreeL.BPres`, isomorphic to `FreeL R V` as a symmetric operad, `FreeL.toBP`, `FreeL.fromBP`); so `FreeL.shuffleEquiv` in every arity and the shuffle-monomial basis `FreeL.shuffleBasis`; for generators of arity two (`B = BinGen G`, e.g. `FreeL.binBasisOf`) the basis of binary shuffle trees `FreeL.binBasis` and the dimension `(2n - 1)!! \|G\|ⁿ` in arity `n + 1` (`FreeL.finrank_eq_doubleFactorial`) | `ShuffleFreeL.lean` | **proved** |
| **The shuffle basis of the free graded operad** (step 2a of the symmetric–shuffle bridge): for a graded linear species `W` with a homogeneous basis `b k` of each `W (Fin k)`, indexed by `B k` with parities `p k`, and no basis vectors in arity zero, `FreeGrL R W A` has on every finite linear order `A` a basis indexed by the shuffle monomials `SMono B (Finset.range \|A\|)` (`FreeGrL.shuffleBasis`, `FreeGrL.shuffleEquiv`, `FreeGrL.finrank_eq_card`); a basis vector is the evaluation of its tree (`FreeGrL.shuffleBasis_apply`, `FreeGrL.shEv`: a vertex is its generator grafted with its children read from left to right, a corolla a relabelled generator, `FreeGrL.shEv_corolla`), homogeneous of the parity of its vertices (`FreeGrL.par_shuffleBasis`), and composing evaluations at a leaf `m` costs the Koszul sign `σ(\|t'\| · aft_t(m))` of the vertices of `t` after `m` in the preorder (`FreeGrL.comp_shEv`, `FreeGrL.comp_shBasisLab`); independence by coordinates through the root decomposition, dual to the evaluations (`FreeGrL.shCoord_shEv`, `FreeGrL.linearIndependent_shEv`), and spanning by the induction principle of `T(W)` (`FreeGrL.shSpan_eq_top`) | `ShuffleFreeGrL.lean` | **proved** |
| **The bar construction of the free graded operad on binary generators** (step 2b of the symmetric–shuffle bridge): for a graded linear species `E` with an even basis `c k` indexed by `BinGen G k`, `T = FreeGrL K E` and the ideal `Ī` of its operations with at least two inputs (`GrOperadIdeal.atLeastTwo`, without operations in arity at most one, `GrOperadIdeal.atLeastTwo_hI1`), `B(T, Ī)` has the basis of shuffle trees whose vertices are binary shuffle trees with at least two leaves (`ShuffleBarSym.barBasis`); grafting the vertices along cut edges is a bijection onto the valid bar trees of `ShuffleBar` (`ShuffleBarSym.toBar`, `ShuffleBarSym.toBar_injective`, `ShuffleBarSym.exists_toBar`, `ShuffleBarSym.treeEquiv`), a tree with `s` vertices going to a bar tree with `s` components (`ShuffleBarSym.adm_iff`); so the linear equivalence `ShuffleBarSym.Φ` onto the span of the bar trees of arity `n`, a basis vector `t` going to `sign t` times its bar tree, `sign t` the parity of the inversions between the preorder and the key order of the non-root vertices (`ShuffleBarSym.Φ_barBasisN`), maps the trees with `s` vertices onto `ShuffleBar.C n s` (`ShuffleBarSym.map_ΦL_deg`); the evaluation of a shuffle tree with `s` vertices lies in the vertex-count eigenspace `FreeGrL.vx s` (`FreeGrL.shEv_mem_vx`), so in characteristic zero the trees with `s` vertices span `vx s` (`ShuffleBarSym.deg_eq_vx`), the bar differential lowers it by one (`ShuffleBarSym.d_mem_deg`), and both `Φ ∘ Bar.d` and `ShuffleBar.d ∘ Φ` send the trees with `s + 1` vertices into `ShuffleBar.C n s` (`ShuffleBarSym.ΦL_d_mem_C`); the bar differential of any `B(P, I)` is that of a merge structure (`Bar.mergeSp`, `Bar.d_eq_mergeSp_d`), with the Leibniz rule (`Bar.d_comp`); **`Φ ∘ Bar.d = ShuffleBar.d ∘ Φ` on the trees with one or two vertices**, in every arity (`ShuffleBarSym.ΦL_d_of_mem_deg`), the bar differential of a tree with two vertices being the basis vector of the corolla of its merged monomial (`ShuffleBarSym.d_barBasisN_two`) through the merge of two relabelled generators (`Bar.mc_map_ι`) and the composite of two relabelled basis vectors of `T` (`ShuffleBarSym.comp_tBasis`, by `FreeGrL.shEv_relabel`), and its bar tree having one cut edge whose merge is the bar tree of that corolla (`ShuffleBarSym.cutKeys_toBar_two`, `ShuffleBarSym.mergeK_toBar_two`); merging an edge at any depth gives a shuffle tree with the same leaves whose bar tree is the bar tree with that cut edge merged (`ShuffleBarSym.mergeT`, `ShuffleBarSym.mergeT_spec`), with **the sign rule** `sign t · (-1)^p · kzAt t κ · sign (mergeT t κ) = ShuffleBar.sgn (toBar t) κ`, `p` the position of the edge in preorder and `kzAt` the Koszul sign of sorting the children of the merged vertex (`ShuffleBarSym.sign_mergeT`, from the inversions of lists, `ShuffleBarSym.sign_rule_list`), so **`Φ ∘ Bar.d = ShuffleBar.d ∘ Φ` in every degree follows from the expansion of `Bar.d` over the edges with these signs** (`ShuffleBarSym.ΦL_d_of_expansion`, the expansion `ShuffleBarSym.DExpansion`); **the expansion holds on every tree** (`ShuffleBarSym.dExpansion`), so **`Φ ∘ Bar.d = ShuffleBar.d ∘ Φ` on all of `B(T, Ī)(Fin n)`** (`ShuffleBarSym.ΦL_d`), by induction on the vertices (`ShuffleBarSym.dProp_all`): the evaluation of a tree is the composite at a leaf of the tree cut at its last child that is not a leaf and of that child (`ShuffleBarSym.dProp_step`, through `compL_shEv` and the Leibniz rule `d_compL`), and merge-composing the two is the evaluation of the tree with the edge above the child merged, with the sign `(-1)^p kzAt` (`ShuffleBarSym.rmProp`), by moving the other children out (`mcL_compL_par`, `mcL_compL_outer`) down to two basis generators, whose merge is the basis generator of the merged monomial (`ShuffleBarSym.msVal_genBasis`); the Koszul sign of sorting the children comes from the composition signs of putting them back (`ShuffleBarSym.kz_mul_σ_vaft`) | `ShuffleBarSym.lean`, `ShuffleBarSymDiff.lean`, `ShuffleBarSymSign.lean`, `ShuffleBarSymExp.lean` | **proved** |
| **The Koszul criterion for binary quadratic data** (step 2c of the symmetric–shuffle bridge, first part): for `E` with an even basis `c k` indexed by `BinGen G k` over a field `K`, relators `r` of weight at least two (`r n = ∅` for `n < 2`), `P = T(E)/(r)` and the ideal `Ī_P` of its operations with at least two inputs (`ShuffleBarSym.Ipres`, `P` vanishing in arity zero, `ShuffleBarSym.pres_zero`), the hypotheses of `Koszul.isKoszul_iff` hold: no generators with at most one input (`ShuffleBarSym.hEred`), `Ī_P` contains the generators (`ShuffleBarSym.hE_pres`), the units complement `Ī_P` (`ShuffleBarSym.hcompl_pres`), and the unit is free (`ShuffleBarSym.hone_pres`, as `(r) ⊆ Ī`, `ShuffleBarSym.span_le_atLeastTwo`); so in characteristic zero **`Koszul.IsKoszul K E r` iff `P^¡(n) → B(P, Ī_P)(n)` is a quasi-isomorphism for every `n ≥ 2`** (`ShuffleBarSym.isKoszul_iff_toBar`, `ShuffleBarSym.isKoszul_iff_toBar_fin`, by `Homology.map_bijective_iff_of_equiv`); `P^¡(n)` lands in the top degree `n - 1` (`ShuffleBarSym.toBar_mem_vx`, by `FreeGrL.mem_vx_of_binary`), and **degree by degree, `P` is Koszul iff for every `n ≥ 2` the comparison morphism is injective onto the cycles with `n - 1` vertices and every cycle with `s + 1 < n` vertices is a boundary** (`ShuffleBarSym.isKoszul_iff_deg`, from `Bar.map_zero_bijective_iff_deg` for any bar construction, by the decomposition into vertex counts, `Bar.exists_decomp`, `Bar.d_comp_eq_zero`); for relators with at least three inputs the coefficient of the generators descends to `P` and retracts the suspended generators (`ShuffleBarSym.presCoef`, `ShuffleBarSym.barRet`, through the ideal `GrOperadIdeal.atLeast` of the operations with at least three inputs), so the comparison morphism is injective (`ShuffleBarSym.dualToBar_injective`) and **`P` is Koszul iff `P^¡(n)` maps onto the cycles with `n - 1` vertices and every cycle below is a boundary** (`ShuffleBarSym.isKoszul_iff_cycles`) | `ShuffleBarQuot.lean` | **proved** |
| **The bar construction of the presented operad as a quotient** (step 2c of the symmetric–shuffle bridge, second part): **the bar construction is functorial** — a morphism of graded operads `φ : P → P'` sending `I` into `I'` induces `sI → sI'` (`Bar.mapGen`), and the morphism of free graded operads it extends commutes with the bar differentials (`Bar.map_d`), the merge being natural (`Bar.genMap_barMerge`) and relabelling the vertices of trees commuting with contracting an edge, with its sign (`Tree.relabel_contr`, `Tree.contrSgn_relabel`, `FreeGrL.mapF_bas`, `FreeGrL.mapF_barD`); for a morphism of graded linear species `f` onto in every arity, `FreeGrL.mapSp f` is onto (`FreeGrL.mapSp_surjective`) and **its kernel is the ideal generated by `ker f`** (`FreeGrL.mem_kerSpan_iff`); so for `T = FreeGrL K E`, `P = T/(r)` the projection `B(T, Ī) → B(P, Ī_P)` (`ShuffleBarSym.barProjGen`) is a surjective chain map (`ShuffleBarSym.barProj_d`, `ShuffleBarSym.barProj_surjective`) keeping the vertex counts, onto in each (`ShuffleBarSym.exists_lift_vx`), with kernel the ideal `ShuffleBarSym.Krel` generated by the suspended relators (`ShuffleBarSym.mem_Krel_iff`, `ShuffleBarSym.barProjGen_eq_zero_iff`); hence (`Bar.lower_iff_of`, `ShuffleBarSym.lower_iff`), for relators with at least three inputs, in characteristic zero, **`P` is Koszul iff for every `n ≥ 2` `P^¡(n)` maps onto the top cycles and the homology of `B(T, Ī)(Fin n)` modulo `Krel` vanishes below the top degree** (`ShuffleBarSym.isKoszul_iff_free`); through `ΦL` (`Submodule.lower_iff_of_map`, `ShuffleBarSym.lower_iff_shuffle`) **`P` is Koszul iff `ShuffleBar.IsKoszul K R`, given `ΦL (Krel) = ShuffleBar.J K R ⊓ supported (barSet G n)` for `n ≥ 2` and the surjectivity of `P^¡(n)` onto the top cycles** (`ShuffleBarSym.isKoszul_iff_shuffle_of`), the candidate `R` being the shuffle relators `ShuffleBarSym.Rsh`; the first hypothesis is proved in `ShuffleBarJ.lean` for relators of arity three stable under the permutations of `Fin 3`, the second in `ShuffleBarTop.lean` | `BarMap.lean`, `ShuffleBarProj.lean` | **proved** |
| **The bar construction of a dg operad**: for a dg operad `P` and an ideal `I` stable under its differential, `B(P, I)` is a dg cooperad with the sum of the bar differential and **the internal differential**, `s a ↦ -s (∂ a)` applied to the vertices of a tree one at a time (`Bar.dInt`, `Bar.dgCooperad`, `Bar.dgCooperad_d_one`); relabelling one vertex of a planar tree, with the parity of the vertices before it, and the cuts of a relabelled tree (`Tree.relabelAt`, `Tree.bpar`, `Tree.graft_eq_relabelAt`); **the vertex derivation of the free graded operad is an odd derivation and a coderivation** (`FreeGr.vD`, `FreeGr.vD_comp`, `FreeGr.decomp_vD`), **derivations out of the free graded operad are determined by the generators** (`FreeGr.der_ext`), and modulo the linearity relations the vertex derivation is the derivation extending it (`FreeGrL.proj_vD`), so the internal differential is a coderivation squaring to zero (`Bar.decomp_dInt`, `Bar.dInt_dInt`); **it anticommutes with the bar differential** (`Bar.d_dInt`): the anticommutator is a derivation up to the defect of the vertex derivation on merge-composites (`FreeGr.anti_comp`), which the laws of merge-composition reduce to pairs of corollas (`FreeGr.gam_comp_right`, `FreeGr.gam_comp_inner`, `FreeGr.gam_comp_par`, `FreeGr.anti_mem`), where it is the Leibniz rule of `∂` through the merge (`Bar.d_barVal`, `Bar.gam_gen_mem`); **twisting morphisms into a dg operad with values in the ideal lift to morphisms of graded cooperads into its bar construction commuting with the differentials** (`Bar.exists_hom_dg`), over a `ℚ`-algebra with the projectivity hypothesis of `BarAdjunction.lean`, since `π ∘ d_int = -∂ ∘ π` (`Bar.piL_dInt`) and a morphism into the bar construction of a dg operad commutes with the differentials as soon as it does after `π` (`Bar.d_app_eq_app_d_dg`) | `TreeVertex.lean`, `FreeGrVertex.lean`, `BarInternal.lean`, `BarInternalAdj.lean` | **proved** |
| **The universal property of the cut cooperad without projectivity**: for a graded linear species `V` without elements without inputs and a conilpotent coaugmented graded cooperad `C`, over a `ℚ`-algebra, every morphism `C̄ → V` lifts to a coaugmented morphism of graded cooperads `C → T^c(V)` (`FreeGrL.liftCut`), so the coaugmented morphisms `C → T^c(V)` are the morphisms `C̄ → V` (`FreeGrL.cofreeHomEquivCut`, `FreeGrL.existsUnique_liftCut`); the components `(n - 1) fₙ = ∑ fₐ ⋆ f_b` (`CutLift.fN`), their Maurer–Cartan equation in the cobar construction (`CutLift.appDer_τ`), finiteness on the coradical filtration (`CutLift.fN_filt`), and the decompositions from the trees with two vertices (`FreeGrL.cutCoef_sum_twoVertex`, `CutCobar.tw2_inj`, `CutLift.decomp_liftL_split`, `GrCooperad.decomp_app_of_split`) | `CutLift.lean`, `CutCobar.lean`, `FreeGrTwoVertex.lean`, `GrCooperadSplit.lean` | **proved** |
| **The cut cooperad on a species with elements without inputs**: two morphisms of graded cooperads `C → T^c(V)` with the same coefficient of the generators agree, for any graded linear species `V` and any graded cooperad `C`, over a `ℚ`-algebra (`FreeGrL.app_eq_of_genCoef_any`); the cuts of a tree at all the splittings of its inputs are its vertices other than the root (`FreeGr.cuts`, `FreeGr.card_cuts`, `Sym.LinOrd.comp_cancel_of_rank`), and grafting them is `E - (1 - ε)` (`FreeGrL.euler`, `FreeGrL.euler_eq`); so the universal property of the cut cooperad holds for any species, with the projectivity hypothesis of `CutCofreeConil.lean` (`FreeGrL.cofreeHomEquivConilAny`, `FreeGrL.existsUnique_liftConilAny`) | `CutUnique.lean` | **proved** |
| **The van der Laan twisting morphism**: for a dg operad `P` with an even closed idempotent operation `e` with one input and an odd operation `h` with one input with `∂h = e - 1` (`OpRetract`), and an ideal `I` stable under `∂` without operations without inputs, the map `B(P, I) → P` sending a tree to the composite in `P` of its decorations, with `h` on its internal edges and `e` at its root, is a twisting morphism for `d_B + d_int` (`Bar.vdL`, `Bar.vdL_mc`, `Bar.vdLTw`), with values the operations `x` with `e ∘ x = x` (`Bar.lcomp_vdLL`). The trees are evaluated through marked decorations (`VdL.ev`), along which `∂` is a sum of three vertex derivations (`VdL.d_ev`): applying `∂` at the vertices gives the internal differential (`VdL.ev_vD_gD`); removing `h` from the edges gives the bar differential, the decorations at the two ends of an edge composing in `P` as they merge (`VdL.ev_mR_mcomp`, `VdL.ev_vD_gP_mR`); replacing `h` by `e` gives minus the convolution square, a vertex other than the root being the vertex of a cut (`VdL.ev_vD_gE_mR`) | `VanDerLaan.lean` | **proved** |
| **The homotopy transfer theorem for algebras over a cobar construction**: a twisting morphism `α : C → P` with values in `I`, out of a conilpotent dg cooperad, transfers along a retract datum `(e, h)` to the twisting morphism `v ∘ f`, for `f : C → B(P, I)` the morphism commuting with the differentials with `π ∘ f = α` and `v` the van der Laan map, with values the operations `x` with `e ∘ x = x` (`Bar.exists_transfer`), over a `ℚ`-algebra with the projectivity hypothesis of `BarAdjunction.lean`; for dg super modules `V`, `H` with even chain maps `i : H → V`, `p : V → H`, `p ∘ i = 1` (`DGRetract`), **conjugation `F ↦ p ∘ F ∘ (i, …, i)` from `End_V` to `End_H` commutes with the parities, relabellings and differentials, and with the compositions `F ∘ⱼ G` when `i ∘ p ∘ G = G`** (`EndGr.conjE`, `EndGr.conjE_d`, `EndGr.conjE_comp_of_lcomp`), and is inverse to `G ↦ i ∘ G ∘ (p, …, p)` on the operations fixed by `i ∘ p` on both sides (`EndGr.conjE_cconjE`, `EndGr.cconjE_conjE`); so twisting morphisms `C → End_V` with values fixed by `i ∘ p` on the left conjugate to twisting morphisms `C → End_H` (`EndGr.conjTw`), and **a contraction `(i, p, h)`, `d h + h d = i p - 1`, transfers a twisting morphism `C → End_V` vanishing on the cooperations without inputs to one `C → End_H`** (`EndGr.retractE`, `EndGr.exists_transfer_End`), through the dg suboperad `End_V⁺` of the operations with at least one input (`EndGr.posE`), an ideal of itself to which the transfer applies | `VanDerLaanTransfer.lean`, `EndCorner.lean` | **proved** |
| **The comparison morphism onto the top cycles** (step 2c of the symmetric–shuffle bridge, third part): over a field, an element of `M ⊗ N` killed by `g ⊗ 1` and `1 ⊗ h` lies in `ker g ⊗ ker h` (`TensorProduct.mem_range_map_ker`, by flatness), so for an injective morphism of graded cooperads `f : C → B(P, I)` into the trees with `|A| - 1` vertices **the cycles `{y | d (f y) = 0}` form a subcooperad** (`Bar.cycSub`, `Bar.decomp_mem_cyc`: by the coderivation rule the terms `(d f ⊗ f)` and `(τ f ⊗ d f)` of a decomposition have different vertex counts, `TensorProduct.mem_range_of_coderiv`), on which `π ⋆ π` vanishes (`Bar.toLin_star_pi_of_d`, the Maurer–Cartan equation of `π`); for `T^c(sE) → B(P, I)` this gives **`κ_T ⋆ κ_T` in the ideal of the relators on the cycles** (`Koszul.star_mem_of_d`, `Koszul.pi_cutBar`); on a species vanishing in arities at most one the trees with `|A| - 1` vertices have only binary vertices (`FreeGrL.mapSp_trunc_of_top`, `FreeGrL.mapSp_eq_of_top`); so for binary `E` and relators with at least three inputs the cycles of `T^c(sE)` lie in `P^¡` (`ShuffleBarSym.cutCyc_le`, by `Koszul.le_dualSub`) and in characteristic zero **`P^¡(n)` maps onto the cycles of `B(P, Ī_P)(Fin n)` with `n - 1` vertices** (`ShuffleBarSym.toBar_surj_top`); hence **`P` is Koszul iff `B(T, Ī)(Fin n)` modulo `Krel` has no homology below the top degree** (`ShuffleBarSym.isKoszul_iff_free_lower`) and **`Koszul.IsKoszul K E r ↔ ShuffleBar.IsKoszul K R` given only `ΦL (Krel) = ShuffleBar.J K R ⊓ supported (barSet G n)`** (`ShuffleBarSym.isKoszul_iff_shuffle_of_J`), with a first reduction toward that identification for `ShuffleBarSym.Rsh` (proved in the next row): `J R ⊓ supported S` is spanned by the relators substituted in the trees of `S` for `S` closed under permuting labels, such as `barSet G n` (`ShuffleBar.J_inf_supported`, `ShuffleBarRel.lean`) | `ShuffleBarTop.lean`, `ShuffleBarRel.lean` | **proved** |
| **The bridge between the Koszulness of a presented graded operad and of its shuffle operad** (step 2c of the symmetric–shuffle bridge, last part): trees are evaluated in the free graded operad along any family of operations, naturally in the morphisms of generators (`FreeGrL.shEvF`, `FreeGrL.mapSp_shEvF`, from the naturality of grafting `FreeGrL.mapSp_graft_mk`), linearly in the label of one vertex (`FreeGrL.sum_shEvF_replace`); in `T(E)` composing basis vectors at the least leaf of the inner one grafts the binary monomials (`ShuffleBarSym.comp_labBasis`), and every composite is of this form once its inputs are named by values (`FreeGrL.exists_sort`); **for relators `r` concentrated in arity three, spanning a subspace stable under the permutations of `Fin 3`, the ideal `(r)` is on every set of leaves the span of the relators `Rsh` substituted at the edges of the monomials** (`ShuffleBarSym.span_le_relIdeal`, `ShuffleBarSym.ShIT_le`); the edges of the vertex monomials of a shuffle tree are the uncut edges of its bar tree, with the substitutions matching (`ShuffleBarSym.toBar_replace_substAt`, `ShuffleBarSym.exists_of_isUncut`), the sign does not see the vertex labels (`ShuffleBarSym.sign_replace`), and the kernel `Krel` of `B(T, Ī) → B(P, Ī_P)` is spanned by the trees with one vertex labelled by `(r)` (`ShuffleBarSym.Tq_mem_Krel`, `ShuffleBarSym.eq_zero_of_mem_sel`, `ShuffleBarSym.barBasisN_mem_sup`); so **`ΦL (Krel) = ShuffleBar.J K (Rsh c hc r) ⊓ supported (barSet G n)`** (`ShuffleBarSym.map_ΦL_Krel`) and, over a field of characteristic zero, **`Koszul.IsKoszul K E r ↔ ShuffleBar.IsKoszul K (Rsh c hc r)`** (`ShuffleBarSym.isKoszul_iff_shuffle`) | `ShuffleEvF.lean`, `ShuffleRelIdeal.lean`, `ShuffleBarJ.lean` | **proved** |
| **The symmetric–shuffle bridge for generators of any arity**: for `E` with an even basis indexed by `T k`, no generators in arities zero and one, the bar construction `B(T(E), Ī)(Fin n)` has the basis of the shuffle trees of monomials, and **`ΦL`, a basis vector going to its sign times its bar tree, is an injective chain map onto the bar trees with no cut above the root** of the bar construction of the free shuffle operad (`ShuffleAnySym.ΦL_d`, `ShuffleAnySym.ΦL_range`; step 2b). For quadratic relators over a field of characteristic zero: the Koszul criterion `P^¡(n) → B(P, Ī_P)(n)` (`ShuffleAnySym.isKoszul_iff_toBar_fin`), injective by the retraction onto the generators (`ShuffleAnySym.dualToBar_injective`); `B(P, Ī_P)` is `B(T, Ī)` modulo `Krel` (`ShuffleAnySym.mem_Krel_iff`); **`P^¡` maps onto the cycles in the image of `T^c(sE)`** (`ShuffleAnySym.toBar_surj_diag`, the cycles along a morphism with a retraction killing its boundaries being a subcooperad, `Bar.cycSubRetr`), which is the diagonal of the bar trees, as many generators as components (`ShuffleAnySym.exists_diag_lift`, `ShuffleAnySym.exists_cut_of_diag`); and **given subspaces `Id n` stable under the projections onto the bidegrees with `ΦL x ∈ Id n ↔ x ∈ Krel`, `Koszul.IsKoszul K E r` iff every cycle modulo `Id n` with fewer components than generators is a boundary modulo `Id n`** (`ShuffleAnySym.isKoszul_iff_shuffle_of_J`). The ideal of the flagged rules is such a family: the relator ideal `Krel` is spanned by the trees labelled at one vertex by an operation of `(r)` (`ShuffleAnySym.krel_eq_span`), the positions of a bar tree are the positions of the monomials of its vertices (`ShuffleAnySym.exists_bp`, `ShuffleAnySym.toBar_replace_window`), so the contexts of the bar trees with no cut above the root are the contexts of the monomial of a vertex (`ShuffleAnySym.exists_barCtx`, `ShuffleAnySym.exists_ctx_of_barCtx`). Hence, for rules `G` whose leading monomials are not leaves, with tails of as many generators, **whose ideal is the ideal of the relators in shuffle coordinates (hypothesis `hR`), `Koszul.IsKoszul K E r ↔ G.IsKoszul`** (`ShuffleAnySym.isKoszul_iff_rules`). The hypothesis `hR` holds for relators stable under the symmetric groups whose shuffle coordinates lie in the ideal of the rules and rules which are relations of the presented operad (`mem_span_iff_repr_mem_ideal`; contexts of shuffle monomials preserve the ideals of `T(E)`, `mapDomain_mem_IC`), so **for such relators and rules `Koszul.IsKoszul K E r ↔ G.IsKoszul`** (`ShuffleAnySym.isKoszul_iff_rules_of_stable`) | `ShuffleAnySym.lean`, `ShuffleAnySymDiff.lean`, `ShuffleAnySymSign.lean`, `ShuffleAnySymExp.lean`, `ShuffleAnyQuot.lean`, `ShuffleAnyProj.lean`, `ShuffleAnyTop.lean`, `ShuffleAnyDiag.lean`, `ShuffleAnyCrit.lean`, `ShuffleAnyKer.lean`, `ShuffleAnyWindow.lean`, `ShuffleAnyIdeal.lean`, `ShuffleAnyBridge.lean`, `ShuffleAnyRelIdeal.lean`, `ShuffleAnyCtxIdeal.lean` | **proved**, as stated |
| **`Com`, `Lie`, `Ass` and `Pois` are Koszul as symmetric graded operads** (step three of the symmetric–shuffle bridge). The tools are an even binary species from an involution (`BinSp`), relabelling of the `tBasis` vectors along permutations (`ShuffleBarSym.map_tBasis_perm`), and the bridge for relators given as `𝔖₃`-orbits (`ShuffleBarSym.isKoszul_orbitRel_iff`) or as the operations of arity three vanishing in a model (`SymPresB.isKoszul_kerRel_iff`, evaluation of trees `SymPresB.app_tBasis`). The presentations are: `Com` (trivial representation, orbit of the associator), with `Rsh = ComBin.rel K` (`SymPresComLie.rsh_com`); `Lie` (sign representation, orbit of the Jacobiator), with `Rsh = ShuffleBar.dualRel K (ComBin.rel K)` (`SymPresComLie.rsh_lie_eq_dualRel`); `Ass` (regular representation, kernel in the free associative algebra), with `Rsh = AssBin.rel K` (`SymPresAss.Rsh_eq`); and `Pois` (product ⊕ bracket, kernel in the Kirillov–Kostant model), with `Rsh = PoisBin.rel K` (`SymPresPois.Rsh_eq`). So in characteristic zero **each is `Koszul.IsKoszul`** (`SymPresComLie.isKoszul_com`, `SymPresComLie.isKoszul_lie`, `SymPresAss.isKoszul`, `SymPresPois.isKoszul`). Their algebras are those of the `BinPres` operads (`SymPresIdent.lean`, next row) | `SymPresBin.lean`, `SymPresComLie.lean`, `SymPresAss.lean`, `SymPresPois.lean` | **proved** |
| **The step-three presentations have the library's algebras**: an algebra over `Koszul.Pres K E r` on a module in even degree (`SymPresIdent.PresAlg`) is a morphism out of `FreeGrL K E` killing `r` (`SymPresIdent.presAlgEquiv`), so a family of binary operations killing the relators, tested on representatives of an `𝔖₃`-orbit (`SymPresIdent.kills_orbitRel_iff`) or on the shuffle relators of a kernel (`SymPresIdent.kills_kerRel_iff`); hence **`PresAlg` of the step-three `Com`, `Lie`, `Ass` and `Pois` is equivalent to `SymAlgebra` of `FreeBin.BinCom`, `Lie`, `BinAss` and `Pois`** (`SymPresIdent.comEquiv`, `lieEquiv`, `assEquiv`, `poisEquiv`; `Com`, `Lie` and `Pois` over a field in which `2 ≠ 0`, `[NeZero (2 : K)]`, inferred from `[CharZero K]`), through `ComAlg`, `LieAlg`, `AssAlg` and `PoisAlg`, with `FreeBin.BinCom.algebraEquiv`. The operads are isomorphic (next row) | `SymPresIdent.lean` | **proved** |
| **The step-three presentations are the library's operads**: isomorphisms of graded operads (`GrOperadIso`, two morphisms inverse to each other, with the arity-wise linear equivalences `GrOperadIso.linearEquiv`) **`Koszul.Pres K E r ≅ SymGr (BinPres …)`** for `Ass` and `BinAss` over any field (`SymPresIso.assIso`), and over a field in which `2 ≠ 0` for `Com` and `FreeBin.BinCom`, `Lie` and `Lie`, `Pois` and `Pois` (`SymPresIso.comIso`, `SymPresIso.lieIso`, `SymPresIso.poisIso`), each sending generators to generators (`assIso_hom_mu`, `assIso_hom_op`, `comIso_hom_gen`, `lieIso_hom_gen`, `poisIso_hom_mul`, `poisIso_hom_br` and the `_inv_` lemmas). On even parts these are **isomorphisms of symmetric operads `EvenOp K (Koszul.Pres K E r) ≅ BinPres …`** (`SymPresIso.assEvenIso`, `comEvenIso`, `lieEvenIso`, `poisEvenIso`, from the generic `SymPresIso.evenIso`, with the generator lemmas `assEvenIso_hom_mu` and the like), so the dimensions agree arity by arity (`SymOperadIso.finrank_eq`). The relators are tested on free algebras: **the free algebra `S(P, Rⁿ)` over a symmetric operad is faithful in arity `n`** (`Schur.algebra_app_injective`, by the reading `Schur.read` of the multilinear part), so a morphism out of a presented operad kills the relators as soon as the algebras of the target restrict to algebras of the source (`SymPresIso.kills_gr`, `SymPresIso.kills_sym`); the generic statement is `SymPresIso.iso` | `FaithfulAlgebra.lean`, `SymPresIsoGen.lean`, `SymPresIso.lean` | **proved** |
| **Gröbner bases make presented symmetric operads Koszul**: for an even binary graded linear species `E` over a field of characteristic zero and relators of arity three spanning a subspace stable under the permutations of `Fin 3`, `T(E)/(r)` is `Koszul.IsKoszul` when the shuffle relators `Rsh` are a quadratic Gröbner basis (`ShuffleBarSym.isKoszul_of_isGroebner`); for rules on the leaves `0, 1, 2` whose vectors span `Rsh`, `Koszul.IsKoszul K E r ↔ Rules.IsKoszul` (`ShuffleBarSym.isKoszul_iff_rules`), which holds when their critical ambiguities are resolvable (`ShuffleBarSym.isKoszul_of_critical`) | `SymGroebner.lean` | **proved** |
| **The shuffle operads of `Com`, `Ass`, `Pois` and `Lie` are presented by their rules**: isomorphisms of shuffle operads (`ShuffleOperadIso`, a morphism with bijective components being one, `ShuffleOperadIso.ofBijective`) over a field `K`, from the operad presented by the rules to the underlying shuffle operad: `(ComGen.rules K).Presented ≅ Shuf (Lin K ComSet)` (`ComGen.presIso`), `(AssShGen.rules K).Presented ≅ Shuf (Lin K AssSet)` (`AssShGen.presIso`), `(PoisShGen.rules K).Presented ≅ Shuf (Pois K)` (`PoisShGen.presIso`) and, for the Jacobi rule on one generator (`LieSh.rules`), `(LieSh.rules K).Presented ≅ Shuf (Lie K)` (`LieSh.presIso`), each sending generators to generators (`presIso_gen`). `Sym.Com K` and `Sym.Ass K` have the component `K` on the empty set, where a presented shuffle operad vanishes, so for them the morphism is bijective on every nonempty finite linear order (`ComGen.toSymCom_bijective`, `AssShGen.toSymAss_bijective`). The method (`ShufflePresIso.lean`): the monomials of arity three are shuffle composites of the generators (`FreeSh.single_eq_comp_zero`, `FreeSh.single_eq_comp_one`), so the relations are checked in the symmetric operad (`Rules.holds_of_lift`); the lift is onto a quotient of a free symmetric operad whose relabelled generators it reaches (`Rules.presLift_surjective`); and it is bijective when the dimensions agree (`Rules.presLift_bijective`). The library has no dimension of `Lie`, so `Lie` goes through `Pois`: the presented operad of `Lie` is a retract of that of `Pois` (`LieSh.ϱ_comp_ι`), and **`Lie` is a suboperad of `Pois`** (`Lie.toPois_injective`) | `ShufflePresIso.lean`, `ShuffleIsoComAss.lean`, `ShuffleIsoPoisLie.lean` | **proved** |
| **The Jacobi rule is a quadratic Gröbner basis, and `dim Lie(n) = (n - 1)!`**: monomials in the bracket are Poisson monomials (`LieSh.brM`, by `STree.mapV`), their contexts are Poisson contexts, so the ideal of the Jacobi rule maps into that of the Poisson rules (`LieSh.map_ideal_le`), and a monomial in the bracket is normal exactly when its Poisson monomial is (`LieSh.normal_brM`, `LieSh.normal_of_brM`); hence the normal monomials are independent modulo the ideal (`LieSh.disjoint_normal`), **the Lie operad is Koszul** (`LieSh.isKoszul`) and they are a PBW basis (`LieSh.basis`); the reading word is a bijection from the normal Poisson monomials to the arrangements (`LieSh.exists_pois_read_eq`), and those without a product are the ones read from the least leaf, so **there are `(|A| - 1)!` normal monomials** (`LieSh.tailRead_bijective`, `LieSh.card_irr`) and **`dim Lie(n) = (n - 1)!`** (`Lie.finrank_eq`) | `ShuffleAnyLie.lean` | **proved** |
| **Filtered operads: the Rees operad, its fibers, and base change.** For a symmetric operad `P` over `R`, the polynomials `∑ xₚ ħᵖ` with coefficients in `P` are an operad `PolyOp R P` over `R[X]` (`PolyOp.instSymOperad`), and for a filtration `F` the polynomials with `xₚ ∈ F p` are a suboperad, **the Rees operad** (`SymOperadFiltration.Rees`). An operad over an `R`-algebra `S` is an operad over `R` (`ResOp`), and the multiples of a scalar are an ideal (`SymOperadIdeal.smulTop`), so the quotients of the Rees operad by a polynomial are operads over `R` (`SymOperadFiltration.ReesMod`). **The fiber at `ħ = 1` is the operad**: `Rees / (ħ - 1) ≅ P` (`SymOperadFiltration.reesModOneIso`), a polynomial of the Rees operad vanishing at `1` being `ħ - 1` times one of the Rees operad (`SymOperadFiltration.exists_eq_X_sub_one_smul`). **The fiber at `ħ = 0` is the associated graded operad** `Gr = Rees / ħ`: the symbols `F p A → Gr A` are linear and multiplicative (`symb`, `symb_comp`), injective in degree `0` and with kernel `F p` in degree `p + 1` (`symb_zero_eq_zero_iff`, `symb_succ_eq_zero_iff`), they span and are independent across degrees (`exists_sum_symb`, `symb_eq_zero_of_sum`), so `Gr A` is the direct sum of `F 0 A` and the quotients `F (p + 1) A / F p A`. **Base change**: `S ⊗[R] P` is an operad over `S` (`BaseOp.instSymOperad`) with the universal property `Hom_S (S ⊗[R] P, Q) ≃ Hom_R (P, Q)` (`BaseOp.homEquiv`), and `R[X] ⊗[R] P ≅ PolyOp R P` (`BaseOp.polyIso`). **For a weighted set operad** the Rees family of `Rees.lean` is the Rees operad of the weight filtration, `TwLin R[X] W X ≅ Rees` (`SetOperadWeight.reesIso`), its fibers are the twisted linearizations (`SetOperadWeight.reesModIso`), and the associated graded operad is `Gr R W` (`SetOperadWeight.grIso`) | `PolyOperad.lean`, `ScalarRestriction.lean`, `ReesFiber.lean`, `BaseChange.lean`, `ReesWeight.lean` | **proved** |
| **The dimension of the Koszul dual cooperad from a quadratic Gröbner basis**: the Koszul dual cooperad of a shuffle operad presented by relators of arity three, in arity `n`, as the top homology of its bar construction (`ShuffleBar.KD`); the normal bar trees are a basis of the bar construction modulo the relators (`ShuffleBar.normalized_eq`, `ShuffleBar.normalized_injective`), on which the complex is exact below the diagonal (`ShuffleBar.exact_dN`); **its Euler characteristic gives `dim KD(n)` as an alternating sum of numbers of normal bar trees** (`ShuffleBar.finrank_KD`), so **two quadratic Gröbner bases with the same leading monomials have Koszul dual cooperads of the same dimension in every arity** (`ShuffleBar.finrank_KD_eq`); by inclusion and exclusion over the cut edges, **that dimension is the number of monomials all of whose windows are leading** (`ShuffleBar.sum_ncard_nrm`, `ShuffleBar.finrank_KD_eq_ncard`) | `ShuffleKoszulDual.lean` | **proved** |
| **Rescaling the generators**: the weight of a monomial, the product of the scalars of its vertices (`LTree.wt`), is multiplicative under plugging and substitution (`LTree.wt_plug`, `LTree.wt_substAt`) and unchanged by merging along a cut edge (`ShuffleBar.wt_mergeK`); the diagonal rescaling of the bar construction (`ShuffleBar.scaleBar`) commutes with the differential (`ShuffleBar.d_scaleBar`) and carries the relator subcomplex of `R` into that of the rescaled relators (`ShuffleBar.map_scaleBar_J_le`), so **for nonzero scalars it carries the Koszul dual cooperad of `R` onto that of the rescaled relators** (`ShuffleBar.map_scaleBar_KD`) and **their dimensions agree in every arity** (`ShuffleBar.finrank_KD_rescale`); **Koszulness is invariant under rescaling** (`ShuffleBar.isKoszul_rescale`) | `ShuffleRescale.lean` | **proved** |
| **The associated graded of the Koszul dual cooperad**: a weight on a basis grades the free module (`Graded.wproj`), and the associated graded of a subspace for the filtration by weight, the span of its top components (`Graded.grW`), has its dimension (`Graded.finrank_grW`); a weight on the generators weighs bar trees additively, kept by the differential (`ShuffleBar.d_wproj`) and added by substitution (`ShuffleBar.wdegB_substBar`); if `R₀` is spanned by top components of relators of `R`, the relator subcomplex of `R₀` is the associated graded of that of `R` (`ShuffleBar.J_inf_C_eq_grW`) and **the Koszul dual cooperad of `R₀` is the associated graded of that of `R`** (`ShuffleBar.KD_eq_grW`), as soon as the dimensions agree, for instance for two quadratic Gröbner bases with the same leading monomials (`ShuffleBar.finrank_J_inf_C_add`, `ShuffleBar.KD_eq_grW_of_isGroebner`): the Rees family of the Koszul dual cooperad is flat | `ShuffleGraded.lean` | **proved** |
| **Signs of the fully cut bar trees**: the inversions of a list and their sign (`ListInv.sgn`), moving an entry to the front (`ListInv.sgn_move`) and exchanging two values (`ListInv.sgn_swap`); the key and the right label of each vertex of a shuffle monomial (`LTree.vlist`), kept outside a replaced subtree (`LTree.vlist_replaceAt`); the three monomials of arity three (`LTree.mono3_cases`) and their sign `chi3 = (+1, -1, -1)`; the orientation sign of a monomial (`LTree.tauS`, the sign of its right labels in the order of the keys) and the sign of an edge in the bar differential (`LTree.topSgn`): **substituting the monomials `σ` of arity three at an edge, the sign of the new edge times the orientation sign is `± chi3(σ)`, the sign `±` depending only on the edge** (`LTree.topSgn_mul_tauS_substAt`) | `ListInv.lean`, `ShuffleVData.lean` | **proved** |
| **Bar trees with one uncut edge**: on a monomial with distinct labels the key of a vertex determines its path (`LTree.eq_of_key_subtreeAt`) and a flag says whether the key is cut (`ShuffleBar.flagAt_eq`), so such a bar tree has one uncut vertex below the root (`ShuffleBar.eq_of_flagAt_eq_false`); a plugged monomial of arity three determines the monomial and its inputs (`LTree.plug_inj`); the substitutions at the uncut edges sort these bar trees into classes (`ShuffleBar.substBar_eq_substBar`, `ShuffleBar.substBar_eq_iff`, `ShuffleBar.substBar_injective`), and **a chain of degree `n - 2` lies in the relator subcomplex exactly when its coefficients along the substitutions at every uncut edge form a relator** (`ShuffleBar.mem_J_iff_winCoef`) | `ShuffleBarEdge.lean` | **proved** |
| **The Koszul dual operad of a shuffle operad**: the Koszul dual relators, orthogonal to `R` for the pairing twisted by `chi3` (`ShuffleBar.dualRel`, `dualRel_dualRel`, `finrank_dualRel`); the fully cut bar trees are the monomials, twisted by the orientation sign (`ShuffleBar.toMono`, `ShuffleBar.ofMono`), and by the coherence of the signs the differential of a chain of top degree has coefficients `± chi3(σ)` times its values along every edge (`ShuffleBar.d_ofMono_substBar`, `ShuffleBar.winCoef_d_ofMono`): **the Koszul dual cooperad is the space of functions on the monomials whose twisted values at the substitutions at each edge form a relator** (`ShuffleBar.kdEquivKDmono`), **the orthogonal of the ideal of the Koszul dual relators** (`ShuffleBar.KDmono_eq_orthogonal`); so **the Koszul dual operad has the dimension of the Koszul dual cooperad in every arity** (`ShuffleBar.finrank_quotient_dualRel`), and for a quadratic Gröbner basis **the number of monomials all of whose windows are leading** (`ShuffleBar.finrank_quotient_dualRel_eq_ncard`) | `ShuffleKoszulOperad.lean` | **proved** |
| **The associated graded of the Koszul dual operad**: the associated graded of a space of functions on a finite set (`Graded.grF`, `Graded.finrank_grF`); for a diagonal pairing, **the orthogonal of the associated graded is the associated graded of the orthogonal for the reversed weight** (`Graded.orthogonal_grF`); the fully cut bar trees keep the weight (`ShuffleBar.map_toMono_grW`), so if the Koszul dual cooperad of `R₀` is the associated graded of that of `R`, **the ideal of the Koszul dual relators of `R₀` is the associated graded of that of `R` for the dual filtration** (`ShuffleBar.idealOf_dualRel_eq_grF`, a PBW property of the Koszul dual operad), and in arity three **the Koszul dual relators of `R₀` are the leading forms of those of `R`** (`ShuffleBar.idealOf_three`, `ShuffleBar.dualRel_eq_grF`); both hold for two quadratic Gröbner bases with the same leading monomials (`ShuffleBar.idealOf_dualRel_eq_grF_of_isGroebner`) | `ShuffleGradedDual.lean` | **proved** |
| **The Rees module of a weight filtration** and **the Rees family of the Koszul dual cooperad**: for a subspace `V` of `K^α` filtered by a weight, its Rees module over `K[X]` (`Graded.rees`), spanned by the homogenizations (`Graded.homog_mem_rees`, `Graded.eq_sum_homog`); **its fibers** are `V` at `X = 1`, its associated graded at `X = 0` and `V` rescaled by `c^{-W}` at `X = c ≠ 0` (`Graded.evalAt_rees_one`, `Graded.evalAt_rees_zero`, `Graded.evalAt_rees_of_ne_zero`); **it is flat**, an element vanishing at `X = c` being divisible by `X - c` (`Graded.exists_eq_smul_of_evalAt_eq_zero`), **free of rank the dimension of every fiber** (`Graded.free_rees`, `Graded.finrank_rees`), and over an infinite field **the module of polynomial sections of its fibers** (`Graded.mem_rees_iff_evalAt`, `Graded.sections_fiber`); for shuffle operads, the Koszul dual cooperad of the relators rescaled by `c^{-w}` is the rescaled Koszul dual cooperad (`ShuffleBar.KDmono_rescale_pow`), so if the Koszul dual cooperad of `R₀` is the associated graded of that of `R`, **the Rees module of the Koszul dual cooperad of `R` is the family of the Koszul dual cooperads of the rescalings of `R`, degenerating to that of `R₀`** (`ShuffleBar.fiber_rees_KDmono_of_ne_zero`, `ShuffleBar.fiber_rees_KDmono_zero`, `ShuffleBar.finrank_rees_KDmono`, `ShuffleBar.sections_KDmono_eq_rees`) | `ReesModule.lean`, `ShuffleReesKD.lean` | **proved** |
| **The Koszul dual of a shuffle operad with a quadratic Gröbner basis is Koszul**: in arity three every monomial outside the leading monomials `L` is the least monomial of a Koszul dual relator (`ShuffleBar.exists_dualRel_lead`); for the reversed key the monomials with a window outside `L` lead vectors of the ideal of the Koszul dual relators and the monomials all of whose windows lie in `L` span a complement of it (`ShuffleBar.isLeading_dual`, `ShuffleBar.isCompl_dual`, by reduction and the dimension of the Koszul dual operad); so the Koszul dual relators have Gröbner data (`ShuffleBar.dualData`) and **the Koszul dual operad is Koszul** (`ShuffleBar.isKoszul_dualRel`) | `ShuffleDualKoszul.lean` | **proved** |
| **The cobar construction of the Koszul dual cooperad**: the cobar differential cuts an uncut edge and is the transpose of the bar differential for the pairing in which bar trees are orthonormal (`ShuffleBar.δ`, `ShuffleBar.pairL_d_δ`, `ShuffleBar.δ_δ`); the cobar construction is the dual of the bar construction of the Koszul dual operad, the chains orthogonal to its relator subcomplex (`ShuffleBar.CobarOf`, `ShuffleBar.Cobar`, `ShuffleBar.δ_mem_cobarOf`); a chain orthogonal to the bar cycles is a cobar boundary (`ShuffleBar.exists_δ_eq`), so it is exact below the top degree when the Koszul dual operad is Koszul (`ShuffleBar.exact_cobarOf`), and its top-degree boundaries are the ideal of the relators (`ShuffleBar.map_δ_cobar_top`); **for a quadratic Gröbner basis the cobar construction of the Koszul dual cooperad is a resolution of the operad** (`ShuffleBar.cobar_resolution`) | `ShuffleCobar.lean` | **proved** |
| **Contexts in shuffle monomials**: grafting commutes with taking and replacing subtrees (`LTree.plug_plug`, `LTree.subtreeAt_plug`, `LTree.replaceAt_plug`, `LTree.replaceAt_append`, `LTree.replaceAt_plug_leafPos`), and grafting inputs whose least labels increase keeps the windows and grafts their inputs (`LTree.windowRoot_plug`, `LTree.winIns_plug`); **a context** — a vertex whose subtree is a small monomial with inputs grafted in increasing order of least labels (`LTree.IsCtx`) — keeps the monomials and the order of the path-lexicographic keys when the small monomial is replaced (`LTree.IsCtx.ctx_mem_monomials`, `LTree.IsCtx.pathKey_ctx_lt`), and substituting at an edge of the small monomial or of an input is substituting there (`LTree.substAt_ctx`, `LTree.substAt_ctx_ins`); the window of an edge is a context of arity three (`LTree.isCtx_window`) and the subtree spanned by two adjacent edges, truncated and standardized, one of arity four (`LTree.trunc`, `LTree.plug_trunc`, `LTree.isCtx_std`, `LTree.exists_ctx4`); two edges are adjacent, nested in an input of a window, or in disjoint subtrees, where substitutions commute (`LTree.edge_below_cases`, `LTree.path_cases`, `LTree.substAt_comm_of_diverge`) | `ShuffleContext.lean` | **proved** |
| **The syzygies of a quadratic Gröbner basis are generated in arity four**: an abstract Schreyer argument — generators with a leading monomial, any two at the same monomial agreeing modulo lower ones, have no relations beyond those of lower ones (`schreyer`), with standard representations (`exists_mem_span_fst`); the relators are combinations of the normalized leading relators (`LTree.lrel`, `LTree.mem_span_lrel`), every placement is a leading placement (`LTree.exists_lpos_pairOf`, `LTree.syzSpan_le`), and two leading placements at a monomial agree modulo lower ones — by commuting substitutions at disjoint edges (`LTree.spair_comm`, `LTree.spair_nested`, `LTree.spair_diverge`) and by the reduction in arity four at adjacent edges (`LTree.spair_ctx4`); so **a cochain on the relators killing the syzygies of arity four kills those of every arity** (`LTree.KillsSyz`, `LTree.killsSyz_of_four`) and **extends uniquely to the ideal**, a linear map on it taking each relator placed at an edge to its image placed there (`LTree.killsSyz_iff_exists_ext`, `LTree.exists_idealExt`, `LTree.idealExt_unique`) | `ShuffleSyzygy.lean` | **proved** |
| **Monoids for Day convolution are lax monoidal functors** (Day): on Mathlib's Day convolution monoidal structure on `C ⥤ V` (`DayFunctor`), the units of the Day convolution and their whiskerings, associator and unitors (`DayMonoid.ηa`, `DayMonoid.η_associator`, `DayMonoid.ν_leftUnitor`), maps out of a Day convolution and of a double one determined on the units (`DayMonoid.tensor_ext`, `DayMonoid.tensor₂_ext`); a monoid gives a lax monoidal functor and conversely (`DayMonoid.laxMonoidalOfMonObj`, `DayMonoid.monObjOfLaxMonoidal`), **inversely** (`DayMonoid.monObjEquivLaxMonoidal`), monoid morphisms being the monoidal natural transformations (`DayMonoid.isMonHom_iff`); for `C` symmetric, **the commutative monoids are the lax braided functors** (`DayMonoid.isCommDay_iff`, `DayMonoid.laxBraidedOfCommDay`, `DayMonoid.isCommDay_of_laxBraided`) | `DayUnits.lean`, `DayMonoid.lean` | **proved** |
| **Shuffle monomials at the root**: a monomial of arity `n` is a root vertex over two standardized monomials, the left one on a set of labels containing `0` (`LTree.joinAt`, `LTree.joinAt_mem`, `LTree.eq_joinAt`, `LTree.joinAt_injective`); so a property of the root and of the standardized subtrees is counted by the binomial convolution `Σ C(n - 1, i - 1) · #{(e, a, b)}` (`LTree.card_filter_rootP`) | `ShuffleRoot.lean` | **proved** |
| **`LTree` — shuffle tree monomials** (planar binary trees with labelled leaves, least labels increasing at every vertex); **`monomials`, `mem_monomials`, `card_monomials` — there are `(2n - 3)!! \|E\|ⁿ⁻¹` of arity `n`**, by grafting the largest leaf (`graft`, `prune`, `graft_inj`, `exists_graft`) | `ShuffleTree.lean` | **proved** |
| `windows`, `IsNormal` — two-vertex submonomials and normality for arity-three leading monomials; `pathKey` — the path-lexicographic key; **`isNormal_iff` — when every first-slot window leads, the normal monomials are the right combs whose consecutive decorations avoid the leading right combs** | `ShuffleTree.lean` | **proved** |
| `IsLeadingOf`, `IsLeading`, `fiberKer` — leading monomials, and the kernel of a linearized map to a basis or zero; **`isLeading_fiberKer_iff` — its leading monomials are those sent to zero or not least in their fiber** | `LeadingTerm.lean` | **proved** |
| **Substitution at a window** of a shuffle monomial (`LTree.substAt`): it keeps the labels and the shuffle condition (`perm_labels_substAt`, `isShuffle_substAt`, `substAt_mem_monomials`), gives back the monomial for its own window (`substAt_windowAt`), and **is compatible with the path-lexicographic key** (`pathKey_substAt_lt`); non-normal monomials are those with an edge whose window is a leading monomial (`not_isNormal_iff`). **A Gröbner criterion** (`exists_reduction`, `isLeading_iff_of_supportedOn`, `isCompl_supportedOn`): the division algorithm, and leading monomials of an ideal from a model injective on normal monomials | `ShuffleSubst.lean`, `LeadingTerm.lean` | **proved** |
| **`Hadamard S T`** — the Hadamard product of set operads, componentwise; the projections, `lift`, `lift_unique` (it is the product of set operads), `prodMap`, `commIso` | `SetHadamard.lean` | **proved** |
| `PointedSet`, `NonemptySubset` — the set operads of pointed inputs and of nonempty sets of inputs; **`PointedSet.linPermIso : Lin R PointedSet ≅ Perm R`**; singletons `PointedSet → NonemptySubset`; `ComTrias R` | `SetHadamard.lean` | **proved** |
| `LinOrd.equivRank` — a linear order is a ranking; `LinOrd.card` (`n!` orders), `Ass.finrank` | `SetHadamard.lean` | proved |
| **`Dias R`, `Trias R`** — Loday's dialgebras and Loday–Ronco's trialgebras as linearized Hadamard products with `LinOrd`; the five and eleven relations (`DiasSet.relations`, `TriasSet.relations`); dimensions `n · n!` and `(2ⁿ - 1) · n!` (`Dias.finrank`, `Trias.finrank`); the injective morphism `Dias → Trias` | `SetHadamard.lean` | **proved** |
| `sum_split3`, `permComp_apply_lt/mid/ge` — the three ranges | `Perm.lean` | proved |
| **`sum_permComp`** — the total of a composite is the product of the totals | `Perm.lean` | **proved** |
| **`evHom` — summing is a morphism `Perm → Ass`** | `Perm.lean` | **proved** |

**Three notions of Koszul.** The library has three Koszul predicates: `Koszul.IsKoszul`
(`GrKoszulDual.lean`: `ΩP^¡ → P` is a quasi-isomorphism, the textbook notion),
`ShuffleBar.IsKoszul` (`ShuffleKoszul.lean`: the bar homology of a binary shuffle operad vanishes
below the diagonal) and `Rules.IsKoszul` (`ShuffleAnyKoszul.lean`: the same for shuffle operads
with generators of any arity). `ShuffleBridge.lean` translates the binary side into the any-arity
side for generators of arity two only: binary shuffle monomials are any-arity shuffle monomials
(`ShuffleBridge.monoEquiv`), edges are contexts and conversely, the ideal of binary relators is
the ideal of the rules with the same leading monomials whose vectors span them, arity by arity
(`ShuffleBridge.map_idealOf`, `ShuffleBridge.quotEquiv`), and the normal monomials correspond.
So **a binary quadratic Gröbner basis gives `Rules.IsKoszul`**
(`ShuffleBridge.isKoszul_of_isGroebner`), and both predicates at once
(`ShuffleBridge.isKoszul_and_of_isGroebner`); conversely, resolvable rules give a binary Gröbner
basis once its leading condition holds (`ShuffleBridge.isGroebner_of_resolvable`). The
commutative and associative operads pass through it: `ComBin.isKoszul_and_bridge` and
`AssBin.isKoszul_and_bridge` derive both predicates from the binary Gröbner bases alone, the
relators and rules matching by `ComBin.map_rel` and `AssBin.map_rel`. `ShuffleBridgeBar.lean`
compares the bar constructions: binary bar trees are any-arity bar trees with the same cut edges,
merges and signs, so the differentials agree (`ShuffleBridge.barMap_d`); the relator subcomplex
`ShuffleBar.J` and the ideal of the flagged rules `Rules.bar` correspond
(`ShuffleBridge.mem_ideal_of_barMap`, `ShuffleBridge.barMap_mem_J`); and relabelling the leaves
commutes with the differential (`ShuffleBridge.d_relabelM`). So **the two shuffle predicates
agree**: `ShuffleBar.IsKoszul K R ↔ G.IsKoszul` for binary relators `R` and rules `G` on
`0, 1, 2` whose vectors span them (`ShuffleBridge.isKoszul_iff`; `ComBin.isKoszul_iff`,
`AssBin.isKoszul_iff`). The
comparison with `Koszul.IsKoszul` follows Dotsenko and Khoroshkin, who deduce that a symmetric
operad is Koszul exactly when its shuffle operad is, because the forgetful functor carries the
symmetric bar complex to the shuffle one. For binary quadratic data that comparison of bar
complexes is formalized below (steps 2b and 2c), and step three carries `Com`, `Ass`, `Lie` and
`Pois` across it. The
symmetric statement to compare is the Koszul criterion `Koszul.isKoszul_iff` (`P^¡ → B(P, I)` a
quasi-isomorphism), since the shuffle side has a bar construction and no Koszul complex.
`GrShuffle.lean` lays the first link: an even graded operad is a symmetric operad
(`GrOperad.toSymOperad`), the even part of any graded operad is one (`GrOperad.EvenOp`), hence a
shuffle operad through `SymOperad.toShuffle`, with morphisms (`GrOperadHom.toEven`); and a graded
operad presented on even generators is even (`FreeGrL.isEven`, `Koszul.isEven_pres`), so it is
arity by arity a shuffle operad (`Koszul.presEvenEquiv`), a quotient of that of `T(E)`
(`Koszul.presProjSh_surjective`). `GrFreeEven.lean` identifies `T(E)` on even generators with
the ungraded free operad on the linear species `E`, arity by arity and as symmetric operads
(`FreeGrL.freeLEquiv`, `FreeGrL.evenFreeLHom_bijective`). `ShuffleFreeL.lean` is step one of
the bridge: the underlying shuffle operad of `FreeL R V` is the free shuffle operad on a basis of
the generators, with no generators in arity zero (`FreeL.toFreeSh`, `FreeL.ofFreeSh`,
`FreeL.shuffleEquiv`, `FreeL.shuffleBasis`), whatever the action of the symmetric groups on
`V (Fin 2)`, the trivial or the sign representation included; for generators of arity two the
basis is indexed by binary shuffle trees (`FreeL.binBasis`). `ShuffleFreeGrL.lean` is step 2a:
the free graded operad `FreeGrL R W` on a graded linear species with a homogeneous basis of its
generators, none in arity zero, has the basis of shuffle trees `FreeGrL.shuffleBasis` on every
finite linear order, a basis vector being the evaluation of its tree with its vertices composed
in the preorder, homogeneous of the parity of its vertices, so that composing at a leaf costs the
Koszul sign of the vertices after it (`FreeGrL.comp_shEv`). `ShuffleBarSym.lean` starts step 2b:
for even generators of arity two free on `G`, the ideal `Ī` of the operations with at
least two inputs (`GrOperadIdeal.atLeastTwo`), the basis of `B(T(E), Ī)` by shuffle trees whose
vertices are binary shuffle trees (`ShuffleBarSym.barBasis`), their bijection with the bar trees
of `ShuffleBar` (`ShuffleBarSym.treeEquiv`), and the linear equivalence `ShuffleBarSym.Φ` onto
the span of the bar trees of arity `n`, a basis vector going to its bar tree with the sign of the
inversions between the preorder and the key order of its vertices, which maps the trees with `s`
vertices onto `ShuffleBar.C n s` (`ShuffleBarSym.map_ΦL_deg`) and the vertex-count eigenspace
`FreeGrL.vx s` onto it in characteristic zero (`ShuffleBarSym.deg_eq_vx`); and, for any graded
operad, the bar differential as the differential of a merge structure, with its Leibniz rule
(`Bar.d_comp`). `ShuffleBarSymDiff.lean` proves `Φ ∘ Bar.d = ShuffleBar.d ∘ Φ` on the trees with
one or two vertices, in every arity (`ShuffleBarSym.ΦL_d_of_mem_deg`), with the sign convention of
`ShuffleBarSym.sign` unchanged. `ShuffleBarSymSign.lean` merges an edge at any depth
(`ShuffleBarSym.mergeT_spec`), proves the sign rule turning the sign `(-1)^p` of the position of the
edge in preorder and the Koszul sign of sorting the children of the merged vertex into
`ShuffleBar.sgn` (`ShuffleBarSym.sign_mergeT`), and derives `Φ ∘ Bar.d = ShuffleBar.d ∘ Φ` in every
degree from the expansion of `Bar.d` over the edges (`ShuffleBarSym.ΦL_d_of_expansion`).
`ShuffleBarSymExp.lean` proves that expansion on every tree (`ShuffleBarSym.dExpansion`), which
completes step 2b: `Φ ∘ Bar.d = ShuffleBar.d ∘ Φ` on all of `B(T(E), Ī)` (`ShuffleBarSym.ΦL_d`).
`ShuffleBarQuot.lean` starts step 2c: for relators of weight at least two, the hypotheses of
`Koszul.isKoszul_iff` hold for `P = T(E)/(r)` and its ideal `Ī_P` of the operations with at least
two inputs, so `P` is Koszul iff `P^¡(n) → B(P, Ī_P)(n)` is a quasi-isomorphism for every
`n ≥ 2` (`ShuffleBarSym.isKoszul_iff_toBar_fin`); degree by degree, iff `P^¡(n)` maps injectively
onto the cycles with `n - 1` vertices and the homology vanishes below
(`ShuffleBarSym.isKoszul_iff_deg`), and for relators with at least three inputs `P^¡(n)` maps
injectively, so `P` is Koszul iff `P^¡(n)` maps onto the top cycles and the homology vanishes below
(`ShuffleBarSym.isKoszul_iff_cycles`). `BarMap.lean` makes the bar construction functorial
(`Bar.map_d`) and shows that a surjection of generators extends to a surjection of free graded
operads whose kernel is generated by the kernel of the generators (`FreeGrL.mem_kerSpan_iff`);
`ShuffleBarProj.lean` applies this to `B(T(E), Ī) → B(P, Ī_P)`, so `P` is Koszul iff `P^¡(n)`
maps onto the top cycles and `B(T(E), Ī)(Fin n)` modulo the ideal `Krel` of the suspended
relators has no homology below the top degree (`ShuffleBarSym.isKoszul_iff_free`), and proves
`Koszul.IsKoszul K E r ↔ ShuffleBar.IsKoszul K R` given `ΦL (Krel) = J R ⊓ supported` and the
surjectivity onto the top cycles (`ShuffleBarSym.isKoszul_iff_shuffle_of`).
`ShuffleBarTop.lean` proves the surjectivity: the cycles of `T^c(sE)` along `T^c(sE) → B(P, Ī_P)`
form a subcooperad on which `κ_T ⋆ κ_T` lands in the relator ideal, hence lie in `P^¡`, and every
top cycle of `B(P, Ī_P)` comes from one (`ShuffleBarSym.toBar_surj_top`); so `P` is Koszul iff
`ShuffleBar.IsKoszul K R` given only `ΦL (Krel) = J R ⊓ supported`
(`ShuffleBarSym.isKoszul_iff_shuffle_of_J`). `ShuffleBarRel.lean` reduces that identification to
the relators substituted in the bar trees of arity `n` (`ShuffleBar.J_inf_supported`).
`ShuffleRelIdeal.lean` reads the ideal `(r)` of `T(E)` in the shuffle basis: for relators of arity
three spanning a subspace stable under the permutations of `Fin 3`, it is the span of the relators
`ShuffleBarSym.Rsh` substituted at the edges of the monomials (`ShuffleBarSym.span_le_relIdeal`,
`ShuffleBarSym.ShIT_le`). `ShuffleBarJ.lean` proves the identification
(`ShuffleBarSym.map_ΦL_Krel`), which completes step 2c: over a field of characteristic zero,
`Koszul.IsKoszul K E r ↔ ShuffleBar.IsKoszul K (Rsh c hc r)` (`ShuffleBarSym.isKoszul_iff_shuffle`).
Step three matches symmetric presentations of `Com`, `Ass`, `Lie` and `Pois` with the shuffle
relators used here, so the Gröbner and PBW criteria in the table reach `Koszul.IsKoszul`. Over a
field of characteristic zero, **`Com`, `Lie`, `Ass` and `Pois` are Koszul as symmetric graded
operads**:
- `SymPresComLie.isKoszul_com` and `SymPresComLie.isKoszul_lie` (`SymPresComLie.lean`). Their
  generators are the trivial and the sign representation of `𝔖₂`, and their relators are the
  `𝔖₃`-orbits of the associator and of the Jacobiator. `Rsh` is `ComBin.rel K` and
  `ShuffleBar.dualRel K (ComBin.rel K)` (`SymPresComLie.rsh_com`,
  `SymPresComLie.rsh_lie_eq_dualRel`).
- `SymPresAss.isKoszul` and `SymPresPois.isKoszul` (`SymPresAss.lean`, `SymPresPois.lean`). Their
  generators are the regular representation of `𝔖₂`, read for `Pois` as product ⊕ bracket. Their
  relators are all the operations of arity three that vanish in a model: the free
  associative algebra, and the Kirillov–Kostant Poisson algebra `PoisDim.W K`. `Rsh` is
  `AssBin.rel K` and `PoisBin.rel K` (`SymPresAss.Rsh_eq`, `SymPresPois.Rsh_eq`), so for `Pois`
  the relators span associativity, Jacobi and Leibniz.
- The generic tools are in `SymPresBin.lean`:
  - `BinSp`, the species of an involution in arity two;
  - `ShuffleBarSym.map_tBasis_perm`, the relabelling of `tBasis` vectors;
  - `ShuffleBarSym.isKoszul_orbitRel_iff`, the bridge for relators given as `𝔖₃`-orbits;
  - `SymPresB.isKoszul_kerRel_iff`, the bridge for relators given as kernels of a model.
- Their algebras are those of the `BinPres` operads of `BinaryQuadratic.lean`
  (`SymPresIdent.lean`): algebras over `Koszul.Pres K E r` on a module in even degree are
  equivalent to algebras over `FreeBin.BinCom`, `Lie`, `BinAss` and `Pois`
  (`SymPresIdent.comEquiv`, `SymPresIdent.lieEquiv`, `SymPresIdent.assEquiv`,
  `SymPresIdent.poisEquiv`).
- The presented operads are the `BinPres` operads (`SymPresIso.lean`): there are isomorphisms
  of graded operads `Koszul.Pres K E r ≅ SymGr (BinPres …)` onto `FreeBin.BinCom`, `Lie`,
  `BinAss` and `Pois` (`SymPresIso.comIso`, `SymPresIso.lieIso`, `SymPresIso.assIso`,
  `SymPresIso.poisIso`), which send generators to generators. The relators are tested on free
  algebras, which are faithful (`Schur.algebra_app_injective`, `FaithfulAlgebra.lean`), so no
  monomial of arity three is computed.
- On even parts these are isomorphisms of symmetric operads
  `EvenOp K (Koszul.Pres K E r) ≅ BinPres …` (`SymPresIso.assEvenIso`, `SymPresIso.comEvenIso`,
  `SymPresIso.lieEvenIso`, `SymPresIso.poisEvenIso`).
- The isomorphisms and the equivalences of algebras hold for `Ass` over any field, and for
  `Com`, `Lie` and `Pois` over a field in which `2 ≠ 0` (`[NeZero (2 : K)]`, inferred from
  `[CharZero K]`). Koszulness is proved in characteristic zero.

The concrete Gröbner bases are those of
`Com`, on the binary side (`ComBin.isGroebner`, `ShuffleBinCom.lean`) and on the any-arity side
(`ComGen.rules`, `ShuffleAnyCom.lean`); with them `Com` is Koszul in the two shuffle senses, and
so is the binary shuffle operad of its Koszul dual relators (`ComBin.isKoszul_dualRel`). Those
dual relators are the multiples of the Jacobi relator (`ComBin.dualRel_rel`,
`ShuffleKoszulDuals.lean`), and the operad they present has dimension `(n - 1)!` in arity `n ≥ 2`
(`ComBin.finrank_quotient_jac`), that of `Lie`; it is not compared with the symmetric
`Operad.Lie`, whose dimensions the library does not compute. Those of `Ass` are on the binary
side (`AssBin.isGroebner`, `ShuffleBinAss.lean`) and on the any-arity side (`AssShGen.rules`,
`ShuffleAnyAss.lean`), where the ideal of the rules is the kernel of the evaluation to words
(`AssShGen.ideal_eq_ker`) and the quotient on `n` leaves has dimension `n!`
(`AssShGen.finrank_eq_factorial`); with them `Ass` is Koszul in the two shuffle senses. On the
binary side `Ass` is self-dual: its Koszul dual relators are its relators rescaled by
`x₂x₁ ↦ -x₂x₁` (`AssBin.dualRel_rel`), so the two presented operads are isomorphic in every arity
(`AssBin.quotDualEquiv`). There too the ideals are kernels, of the augmentation for `Com` and of
the evaluation to words for `Ass` (`ComBin.idealOf_eq_ker`, `AssBin.idealOf_eq_ker`), so in arity
`n ≥ 1` the presented operads are `K` and the span of the `n!` arrangements (`ComBin.quotEquiv`,
`AssBin.quotEquiv`), the dimensions of `Sym.Com` and `Sym.Ass` (`AssBin.finrank_quotient_eq_sym`).
These are linear isomorphisms in each arity: the binary side defines no compositions on its
quotients. On the any-arity side the presented shuffle operads are the underlying shuffle
operads (`SymOperad.toShuffle`) of the commutative operad `Lin K ComSet` and of the associative
operad `Lin K AssSet` (`ComGen.presIso`, `AssShGen.presIso`, `ShuffleIsoComAss.lean`), and those
of `Sym.Com` and `Sym.Ass` on every nonempty set of inputs; likewise for `Pois` and, with the
Jacobi rule on one generator, for `Lie` (`PoisShGen.presIso`, `LieSh.presIso`,
`ShuffleIsoPoisLie.lean`). `Pois` is Koszul in the two shuffle senses as well.
Its Gröbner basis is on the any-arity side (`PoisShGen.rules`, `ShuffleAnyPois.lean`), for the path
order of the word order of `PoisDim.PW` (more brackets first, then fewer products): six rules,
associativity twice, Jacobi, and Leibniz three times, led by the three monomials with a product
below a bracket. Normal monomials are at most `|A|!` on `A`, read as words through
`PoisDim.read_injective` (`PoisShGen.card_irr_le`); the values of the monomials in the
Kirillov–Kostant model contain `|A|!` independent ones (`PoisShGen.factorial_le_finrank`); so the
evaluation is injective on the normal monomials (`PoisShGen.eq_zero_of_evL`), the rules are a
quadratic Gröbner basis (`PoisShGen.res_amb`), `Pois` is Koszul (`PoisShGen.isKoszul`), the ideal
is the kernel of the evaluation (`PoisShGen.ideal_eq_ker`) and the quotient on `n` leaves has
dimension `n!` (`PoisShGen.finrank_eq_factorial`). On the binary side (`ShuffleBinPois.lean`) the
relators are the kernel of the evaluation in arity three (`PoisBin.rel`), spanned by the six rules
(`PoisBin.rel_eq_span`, `PoisBin.map_rel`), and the bridge gives `PoisBin.isKoszul`,
`PoisBin.isKoszul_and` and `PoisBin.isKoszul_iff`. The binary key `LTree.pathKey`, which compares
path lengths first, admits no quadratic Gröbner basis for these relators (26 normal monomials in
arity four, by a script), so binary Koszulness comes only through the bridge. On the binary
side `Pois` is self-dual up to exchanging the product and the bracket: its Koszul dual relators are
its relators relabelled along that exchange (`PoisBin.dualRel_rel`), so the two presented operads
are isomorphic in every arity (`PoisBin.quotDualEquiv`), and the dual relators present a Koszul
operad (`PoisBin.isKoszul_dualRel`), Koszulness being invariant under relabelling the generators
(`ShuffleBar.isKoszul_relabel`, `ShuffleRelabel.lean`). No operad is proved Koszul in the sense of
`Koszul.IsKoszul`.
Likewise the relators of "quadratic data" are *arbitrary* sets, and the theorems about
`Koszul.IsKoszul` hold in that generality. Weight two is a separate hypothesis
(`Koszul.IsQuadratic`), under which, over a field of characteristic zero, `P^¡ = C(sE, s²R)`
(`Koszul.dualSub_eq_coquadSub`); there `s²R` is the preimage of `R` under `κ_T ⋆ κ_T` on the trees
with two vertices, a map that is a bijection `T^c(sE)^{(2)} ≃ T(E)^{(2)}` when `E` has no elements
without inputs (`Koszul.starEquiv`), and `s²R` is exactly the part of `P^¡` with two vertices
(`Koszul.dual_inf_wtEqL`).

`Ass` is not decoration: it is the smallest instance that exercises every axiom, so proving it
confirms the axiom set is consistent and the reindexings line up.

Note it is `Ass`, **not** `Com`. As a *non-symmetric* operad, one generator per arity means one
planar way to combine `n` inputs in order — associative algebras. `Ass` and `Com` only separate
once symmetric group actions exist.

### The endomorphism operad

`End R V n = MultilinearMap R (fun _ : Fin n => V) V`, with `comp` built by hand rather than
assembled from mathlib combinators, so that it is *definitionally* transparent — which is what
makes the four axiom proofs tractable.

The organising trick is that the inputs `Fin (a + n + b)` split into just **two** kinds: those
consumed by the inserted operation (`midIdx`) and those surviving into the outer one (`outIdx`).
Because `outIdx` covers the blocks before *and* after the slot uniformly, multilinearity is a
two-case argument rather than three, and each associativity proof bottoms out at
`v ⟨X, _⟩ = v ⟨Y, _⟩` with `X = Y` by `omega`. Sequential associativity needs a 3-way split on
the input position; parallel needs 5 (before slot 1, slot 1, between, slot 2, after).

### The total space and `⋆`

Grade by **arity minus one**: `α : P (j + 1)` has degree `j`. Then

    α ⋆ β = ∑ i, α ∘ᵢ β

is degree-additive, and — a real payoff of the positional convention — the sum needs **no
reindexing at all**: every summand `compFin i α β` already lands in `P ((j+1)-1+(k+1))`, which
Lean reduces definitionally to `P (j+k+1)`, independently of which slot `i` was used.

Both unit laws are proved. They are not symmetric, and the asymmetry is real rather than
cosmetic: `α ⋆ 1 = (arity) • α` holds on the nose because `j + 0` *is* definitionally `j`,
whereas `1 ⋆ β = β` needs a reindexing because `0 + k` is *not* definitionally `k` — `Nat.add`
recurses on its second argument. The statement in the file records this honestly rather than
hiding it.

The commutator `⁅α, β⁆ = α ⋆ β - β ⋆ α` is defined and proved antisymmetric.

### Capstone: algebras over `Ass` are associative algebras

`AssAlgebra.mul_assoc` derives a classical theorem from the abstract machinery. The proof is the
intended use of an operad in miniature:

1. In `Ass` the two ternary operations built from the binary generator are equal — both are
   `1 * 1` — and this is true by `rfl` (`ass_comp_eq`).
2. Pushing that one equation through the algebra morphism turns it into an equation between two
   elements of `End R V 3`.
3. Evaluating on `![x, y, z]` and computing the two tuples gives
   `mul (mul x y) z = mul x (mul y z)`.

Associativity is *derived*; nothing about it is assumed. This exercises the entire stack —
operad axioms, `End`'s explicit composition, morphisms, algebras — end to end.

## The symmetric spine: settled

**Decision: index by finite sets and bijections (species), not by `ℕ` with `Σₙ`-actions.**

The positional convention cannot carry symmetric operads. Applying `σ ∈ Σ_(a+1+b)` moves the
distinguished slot from `a` to `σ a`, so left equivariance is only *stateable* as

    comp a b (σ • α) β = blockPerm σ a b n • reindex _ (comp (σ a) (a + b - σ a) (reindex _ α) β)

which reintroduces the subtraction the convention exists to avoid, and requires constructing the
block permutation `blockPerm σ a b n : Perm (Fin (a + n + b))` explicitly, with inverse proofs.
Right equivariance stays clean; left does not.

The three candidates, judged against what this session actually cost:

1. **`ℕ`-indexed + `Σₙ`-actions.** Rejected, as above.
2. **Total composition** `γ : P k ⊗ P n₁ ⊗ ⋯ ⊗ P n_k → P (∑ nᵢ)`, with the standard
   block-permutation equivariance axiom. Stateable, but every coherence condition then lives over
   `Fin (∑ i, n i)`. That is the decisive objection: the whole reason the current spine is
   pleasant is that `omega` discharges every coherence goal, and **`omega` cannot reason about
   `Finset.sum`**. Adopting this trades linear arithmetic for `Finset` reindexing lemmas.
3. **Species.** `P S → ((s : S) → P (T s)) → P (Σ s, T s)`, indexed by finite types and functorial
   in bijections. Associativity is `Equiv.sigmaAssoc`; the unit laws are the `Σ`-unit
   equivalences; **there is no arithmetic at all**, and crucially **equivariance is free** — it is
   functoriality on the groupoid of bijections, not an extra axiom, so no block permutation ever
   has to be constructed.

The empirical evidence from building `End` is what settles it. The expensive part of this session
was not the algebra but constructing explicit `Fin` maps and proving their properties — `outIdx`,
`insTuple`, injectivity, case coverage — roughly 300 lines for a *single* construction. Block
permutations for option 1, or `Finset.sum` reindexing for option 2, are that same cost again and
worse. Option 3 pays it exactly once, in mathlib's existing `Equiv` API.

**Encoding plan.** `Species R` as a family `(S : Type) → [Fintype S] → ModuleCat R` together with
`map : (S ≃ T) → (obj S ≅ obj T)` and functoriality; `SymOperad` extends it with a unit in
`obj PUnit` and the sigma-indexed composition. The two open encoding questions, deliberately not
guessed at here, are whether to bundle via `ModuleCat` or carry `AddCommGroup`/`Module` instances
as separate fields, and where the universe of `obj` sits relative to the index types.

The `ℕ`-indexed non-symmetric spine in `Operad/Basic.lean` is **kept**, not replaced: it stays the
computational layer (it is the one that evaluates on concrete small cases), and the skeletal
equivalence to the species picture is a later bridge.

**Total composition.** May's definition of an operad by total composition
`γ x y : P (Σ a, B a)` is equivalent to the partial-composition definition used here.
`Operad/MayOperad.lean` builds total composition from partial composition and proves May's axioms
(equivariance, the unit laws, and associativity along `Equiv.sigmaAssoc`); in modules it is
multilinear (`SymOperad.totalL`). `Operad/MayClass.lean` builds partial composition from total
composition and proves that the two constructions are inverse to each other
(`MaySetOperad.toSetOperad_toMaySetOperad`, `MaySetOperad.toMaySetOperad_toSetOperad`).

**Species, free operads and free algebras.** `Operad/SpeciesOp.lean` has species of sets and of
modules indexed like operads, with the skeleton (a morphism of species is an equivariant family on
the `Fin n`). `Operad/FreeSpecies.lean` builds the free operad on a set species and on a linear
species, with their universal properties (`FreeSp.homEquiv`, `FreeL.homEquiv`).
`Operad/FreeLin.lean` compares the two on the linearization `LinSp R X` of a set species `X`:
**the free operad on the linearization is the linearization of the free set operad**,
`FreeL R (LinSp R X) ≅ Lin R (FreeSp X)` (`FreeL.linIso`), so it has a basis indexed by
`FreeSp X` (`FreeL.linBasis`).
`Operad/Schur.lean` presents the Schur functor `S(P, V) = ⊕ₙ P(n) ⊗_{Σₙ} V^{⊗n}` as a module, and
`Operad/FreeAlgebra.lean` makes it the free `P`-algebra on `V`. Operations act by total composition,
every algebra acts through total composition (`SymAlgebra.act_total`), and morphisms of algebras out
of `S(P, V)` are the linear maps out of `V` (`Schur.liftEquiv`). `Operad/ComAlgebra.lean` shows
that algebras over `Com` are commutative algebras (`ComAlg.toCommRing`, `ComAlg.ofCommAlgebra`,
`ComAlg.homEquiv`) and that the free `Com`-algebra is Mathlib's `SymmetricAlgebra`
(`Schur.isSymmetricAlgebra_com`). `Operad/AssFree.lean` does the same for `Ass`: a linear order acts
as the ordered product (`Sym.LinOrd.oprod`, compatible with relabelling and composition through the
ordered lists of `Sym.LinOrd.toList`), `Ass`-algebras are associative algebras
(`Sym.AssAlg.toRing`, `Sym.AssAlg.ofAlgebra`, `Sym.AssAlg.homEquiv`), and **the free `Ass`-algebra is
Mathlib's `TensorAlgebra`** (`Schur.tensorAlgebraEquiv`). `Operad/LieFree.lean` does it for `Lie`:
a linear map commuting with the generators of a presented operad is a morphism of algebras
(`SymOperadIdeal.algHomOfGen`), so morphisms of `Lie`-algebras are the linear maps preserving the
bracket (`Lie.homEquiv`); when `2` is invertible, `Lie`-algebras are Mathlib's Lie algebras
(`LieAlg.toLieAlgebra`, `LieAlg.ofLieAlgebra`, `LieAlg.homEquiv`), the free `Lie`-algebra on a module
is the free Lie algebra on it (`Schur.lieLift`), and **the free `Lie`-algebra on `X →₀ R` is
Mathlib's `FreeLieAlgebra R X`** (`Schur.freeLieAlgebraEquiv`). `Operad/Composite.lean` builds **the composition product of linear species**: `(M ∘ N)(S)` is
spanned by `⟨m; y; e⟩` with `m ∈ M A`, `y a ∈ N (B a)` and `e : (Σ a, B a) ≃ S`, up to
multilinearity and relabelling (`Composite`, `Composite.lift`); it is a species, functorial in both
variables (`Composite.map₂`), with unit the species `I` and unitors (`Composite.leftUnitorEquiv`,
`Composite.rightUnitorEquiv`). `Operad/CompositeAssoc.lean` proves **associativity**: the associator
`(M ∘ N) ∘ L ≅ M ∘ (N ∘ L)` (`Composite.assocEquiv`), whose inverse is multilinear in the classes
of the slots and respects their relations slot by slot. `Operad/OperadMonoid.lean` proves that
**operads are the monoids for the composition product** (`SymMonoid`): an operad multiplies by total
composition (`SymOperad.toSymMonoid`), a monoid composes partially through May's definition
(`SymMonoid.toSymOperad`), and the two constructions are inverse
(`SymOperad.toSymMonoid_toSymOperad`, `SymMonoid.toSymOperad_toSymMonoid`). `Operad/SymCooperad.lean` has symmetric
cooperads with infinitesimal decompositions `C (Without A i ⊕ B) → C A ⊗ C B`, their morphisms, the operad
structure on the linear dual of a cooperad (`SymCooperad.instSymOperadDual`), and the commutative
cooperad, whose dual is `Com`. `Operad/DecCooperad.lean` makes the linearization of a set operad
with finitely many factorizations of each operation into a cooperad, **the decomposition
cooperad** `Δᵢ x = ∑_{p ∘ᵢ q = x} p ⊗ q` (`Lin.instSymCooperad`), whose axioms are those of the
set operad read on coefficients (`Lin.decompL_apply`), and shows that **cooperad morphisms into it
are transposed operad morphisms**: a morphism `C → R[S]` is a locally finite morphism of set operads
from `S` to the dual operad of `C` (`Lin.coHomEquiv`). `Operad/Conilpotent.lean` has
coaugmentations, **the coradical filtration** (`SymCooperad.filt`, increasing by
`SymCooperad.filt_mono`) and **conilpotent cooperads**, those whose filtration is exhaustive; the
decomposition cooperad of a set operad with a connected weight is coaugmented and conilpotent
(`Lin.conilpotent`). `Operad/CofreeCooperad.lean` cuts planar trees in all possible ways
(`Tree.cuts`, `Tree.mem_cuts`), so the free set operad has finite factorizations
(`FreeReg.instFiniteFactFreeSet`) and every tree is trivial, a corolla, or a composite of two trees
with vertices (`FreeSet.shape`); its decomposition cooperad is **the cofree conilpotent cooperad**
on generators of any arity: for a conilpotent cooperad `C`, a morphism of coaugmented cooperads into
it is the same as a family of maps `C (Fin k) → R[T k]` killing the coaugmentation
(`Cofree.homEquiv`, `Cofree.existsUnique_lift`), the point being that over a conilpotent cooperad
every such family is locally finite (`Cofree.locallyFinite`). `Operad/CofreeSpecies.lean` builds **the
cofree conilpotent cooperad on any linear species** `V` over a `ℚ`-algebra (`CofreeSp R V`), the
trees with vertices decorated by `V` cut in all possible ways, and proves its universal property
with no freeness or projectivity: for `V` without elements without inputs and a conilpotent
coaugmented symmetric cooperad `C`, the coaugmented morphisms of cooperads `C → T^c(V)` are the
morphisms of linear species `C → V` killing the coaugmentation (`CofreeSp.homEquiv`,
`CofreeSp.existsUnique_lift`). It is the even case of the graded statement of
`Operad/CutLift.lean`: a symmetric cooperad is a graded cooperad concentrated in even parity
(`Ev.instGrCooperad`), with the same coaugmentation and coradical filtration, and the cut
cooperad on an even species is even, so its parallel coassociativity has no sign
(`sswapLast_of_even`, `CofreeSp.instSymCooperad`). The comparison with `Cofree R T` for a species
free over a collection is not included.

**Shuffle operads.** `Operad/ShuffleOperad.lean` defines shuffle operads on ordered species, with
partial compositions along shuffles (`IsShuffle`), their morphisms, ideals and quotients, and the
forgetful functor from symmetric operads (`SymOperad.toShuffle`), which transports morphisms,
ideals and quotients. `Operad/ShuffleIdeal.lean` shows that every relabelled composite is a shuffle
composite of relabelled operations, and that the forgetful image of the ideal generated by
relators is the shuffle ideal generated by all their relabellings (`SymOperadIdeal.toShuffle_span`),
so presentations are transported; the underlying shuffle operad of a presented operad is generated
by the relabelled generators (`Pres.shuffle_hom_ext`). `Operad/PlanarFree.lean` shows that planar
trees of any arity form the free non-symmetric set operad (`TreeOfArity.homEquiv`), and that the
free symmetric set operad on generators of any arity is the regular operad of planar trees
(`FreeReg.regIso`), with a basis and the dimension `n!` times the number of planar trees.

**Colored operads.** `Operad/Colored.lean` defines colored operads in the species convention, with
relabellings and partial compositions carrying proofs that the colors match (`ColOperad`), their
morphisms, the endomorphism colored operad of a family of modules (`ColEnd.instColOperad`) and
algebras over colored operads (`ColAlgebra`). Operads are one-colored operads
(`SymOperad.toCol`, with the same morphisms `SymOperad.colHomEquiv`) with the same algebras
(`SymOperad.colAlgebraEquiv`).

**Cyclic operads.** `Operad/Cyclic.lean` defines cyclic operads in the entries-only form: a linear
species with gluings `C X → C Y → C ((X ∖ a) ⊔ (Y ∖ b))` of an entry of one operation to an entry
of another, equivariant, commutative and associative, with a two-entry unit (`CycOperad`). Its
underlying operad `A ↦ C (Option A)` (`CycOperad.toSymOperad`) carries the extended symmetric
action by all bijections of the entries, which fixes the unit and is compatible with composition
in the sense of Getzler–Kapranov (`CycOperad.reroot_comp_inl`, `CycOperad.reroot_comp_inr`); the
commutative cyclic operad has underlying operad `Com`. `Operad/CyclicExt.lean` proves the
converse: on a species vanishing on empty sets of entries, **cyclic operad structures are the
operad structures on `C ∘ Option` with a compatible extended action** (`CycOperad.extEquiv`), the
gluing being recovered by rooting at any entry (`CycOperad.compX_root`, `CycOperad.compX_eq_compY`).

**Homological algebra.** `Operad/Perturbation.lean` has the homology of a module with a square-zero
endomorphism, induced maps of chain maps and their invariance under chain homotopy, contractions
(strong deformation retracts with the side conditions), which induce isomorphisms on homology
(`Contraction.homologyEquiv`), and **the homological perturbation lemma** (`Contraction.perturb`):
a perturbation `δ` of the differential with `1 - δ h` invertible transfers the contraction, with
explicit formulas, the key identity being `d A + A d + A ι π A = 0` (`Contraction.perturb_key`).

**Koszul signs and A∞-algebras.** `Operad/KoszulSign.lean` treats a super module as a module with
an involution `ε`; inserting a homogeneous operation of parity `q` into a slot twists the inputs
before it by `ε^q` (`End.kcompFin`). Sequential associativity holds on the nose and parallel
associativity up to the Koszul sign (`End.kcompFin_assoc_seq`, `End.kcompFin_assoc_par`), so the
Koszul circle product satisfies the graded pre-Lie identity (`End.kstar_assoc_symm`), an odd
operation cancelling against itself without division by two (`End.kstar_kstar_odd`).
`Operad/AInfinity.lean` extends this to families of all arities (`AInf.tstar`,
`AInf.tstar_assoc_symm`), defines A∞-structures in the bar convention as odd families with
`b ⋆ b = 0` (`AInf.IsAInf`), proves that **the Hochschild differential of an A∞-structure squares
to zero** (`AInf.hoch_hoch`), and identifies dg algebras with the A∞-structures concentrated in
arities one and two (`AInf.isAInf_dga_iff`).
`Operad/AInfMorphism.lean` has **∞-morphisms of A∞-algebras**. Multilinear series `V ⇝ W` compose
along compositions of the arity, associatively and unitally (`MSer.comp_assoc`, `MSer.comp_id`,
`MSer.id_comp`). Writing `V̂ = V ⊕ θV` for the extension by an odd parameter, an even series `f`
extends to `f̂ : V̂ ⇝ Ŵ`, functorially (`MSer.hat_comp`), and an A∞-structure `b` becomes the series
`β_b = 1 + θ b : V ⇝ V̂` (`AInf.bser`). An ∞-morphism is an even series with `f̂ ∘ β_b = β_{b'} ∘ f`
(`AInf.IsInfMorph`): in arity one `f₁` is a chain map, in arity two it is multiplicative up to the
homotopy `f₂` (`IsInfMorph.chain`, `IsInfMorph.mul`). **∞-morphisms compose and the identity is
one** (`IsInfMorph.comp`, `IsInfMorph.id`), and a linear map is an ∞-morphism exactly when it is a
strict morphism (`AInf.isInfMorph_lin_iff`).

**Gerstenhaber and BV algebras.** `Operad/GerBV.lean` proves **Koszul's theorem**: for a graded
commutative product and an odd operator `Δ` with `Δ² = 0` of order at most two (a BV algebra,
`GerBV.IsBV`), the derived bracket `[x, y] = σ|x| (Δ(xy) - Δ(x) y - σ|x| x Δ(y))` is a Gerstenhaber
bracket: graded antisymmetric, a graded derivation of the product, satisfying the graded Jacobi
identity, with `Δ` a derivation of it (`GerBV.IsBV.bracket_antisymm`, `bracket_mul_right`,
`bracket_jacobi`, `GerBV.Δ_bracket`). The Jacobi identity needs only `Δ² = 0` and the order
condition (`GerBV.dev_jacobi`).

**The hypercommutative operad.** `Operad/HyperCom.lean` presents Getzler's operad `HyperCom` (the
homology of the moduli spaces `M̄₀,ₙ₊₁`, concentrated in even degrees) by one totally symmetric
generator `mₙ` in each arity `n ≥ 2` and the **WDVV relations**
`∑_{i, j ∈ S, k ∉ S} m(m(x_S), x_{Sᶜ}) = ∑_{i, k ∈ S, j ∉ S} m(m(x_S), x_{Sᶜ})`
(`HyperComOp`, `HyperCom.hcRel`). **Its algebras are the hypercommutative algebras**
(`HyperComOp.algebraEquiv`): totally symmetric operations satisfying the WDVV identities (`HCAlg`).
In arity three the WDVV identity is associativity, so the binary operation is a commutative
associative product (`HCAlg.mul_comm`, `HCAlg.mul_assoc`), and commutative algebras are
hypercommutative, with no higher operations (`HCAlg.ofComm`). `Operad/HyperComDim.lean` computes
**`dim HyperCom(n) = 0, 1, 1, 2` for `n = 0, 1, 2, 3`** (`HyperCom.finrank_one`, `finrank_two`,
`finrank_three`): by the induction principle of presented operads (`SymSuboperad.mem_of_presGen`,
`Operad/SymSuboperad.lean`) every operation of arity at most three is spanned by `m₃` and the
relabellings of `m₂ ∘ m₂`, all equal by the WDVV relations (`HyperCom.map_c22_eq_all`); the scalar
algebras `μₙ = cₙ · product` (`HCAlg.scal`) separate `m₃` from `m₂ ∘ m₂`.
`Operad/HyperComFour.lean` computes **`dim HyperCom(4) = 7`** (`HyperCom.finrank_four`), over any
field. A basis (`HyperCom.seven`): `m₄`, the iterated product, `m₃(m₂(x₀, x₁), x₂, x₃)` and the
four operations `m₂(m₃(…), x_a)`. A relabelling of a composite of totally symmetric operations
only depends on where the inner inputs go (`SymOperad.map_comp_eq_of_symm`), so there are four
composites `tOp a = m₂(m₃(…), x_a)` and six composites `pOp a b = m₃(m₂(x_a, x_b), …)`; the
product `m₂` is associative in the operad, so the commutative operad maps to `HyperCom`
(`HyperCom.ofCom`) and there is one iterated product; these and `m₄` span arity four
(`HyperCom.mem_span_basic4`); the WDVV relation of arity four is
`pOp i j + tOp k = pOp i k + tOp j` (`HyperCom.pOp_add_tOp`), which leaves seven operations
(`HyperCom.span_seven`). They are independent (`HyperCom.linearIndependent_seven`) in a
hypercommutative algebra on `K × K` (`HCAlg.model`, `Operad/HyperComModel.lean`): the product in
arity two, and `μₙ(v) = cₙ h(v₁) ⋯ h(vₙ) · 1` with `h (p, q) = q - p` in arity `n ≥ 3`.

`Operad/HyperComFiveDim.lean` computes **`dim HyperCom(5) = 34`** (`HyperCom.finrank_five`),
over a field in which `2` and `3` are invertible. Thirty-four operations (`HyperCom.basis34`)
span over any commutative ring (`HyperCom.span_basis34`, `Operad/HyperComFive.lean`): the
iterated product, `m₅`, `m₃(x₀ x₁ x₂, x₃, x₄)`, `m₄(x₀ x₁, x₂, x₃, x₄)`, ten operations
`m₃(x_S) · x_d · x_e`, ten operations `m₃(m₃(x_S), x_d, x_e)`, five operations
`m₂(m₃(m₂(x_i, x_j), x_k, x_l), x_e)` and five operations `m₂(m₄(…), x_k)`. An operation of
arity five is a combination of `m₅` and of composites of operations of lower arity
(`HyperCom.mem_span_dec`); a composite of two totally symmetric operations only depends on the
set of its inner inputs (`SymOperad.twoOp`); the WDVV relation of arity five
(`HyperCom.wdvv_five`) identifies the operations `m₄(x_a x_b, …)` up to the others; and the
operations `m₃(x_a x_b x_c, x_d, x_e)` agree up to the others because the relabellings moving
one of them by an element of a span stable under relabelling form a subgroup containing every
transposition (`HyperCom.bqStab_eq_top`). The thirty-four are independent
(`HyperCom.linearIndependent_basis34`): the algebra on `K × K` separates all but the ten
operations `m₃(m₃(x_S), x_d, x_e)` over any commutative ring (`HyperCom.coef_eq_zero`), and a
second hypercommutative algebra, on `K[x]/(x³)` (`HCAlg.cub`, `Operad/HyperComCubic.lean`: the
product, `μ₃(x, x, x²) = 1`, `μ₃(x, x², x²) = x`, `μ₄(x², x², x², x²) = 2`, and zero in higher
arities), separates those ten when `6` is invertible, by a certificate on the triples and pairs
of inputs checked by `decide` (`HyperCom.cert5`). The fields of characteristic two and three
are not covered, and the dimensions in arity six and beyond are not computed.

**Graded and dg operads.** `Operad/DGOperad.lean` defines graded operads in super modules, with a
parity decomposition preserved by relabellings and compositions and parallel associativity up to
the Koszul sign (`GrOperad`), and dg operads, with an odd differential satisfying the Leibniz rule
`d (x ∘ᵢ y) = d x ∘ᵢ y + ε x ∘ᵢ d y` (`DGOperad`). **The homology of a dg operad is a graded
operad** (`DGOperad.instGrOperadHomology`): composites of cycles are cycles, composites with a
boundary are boundaries, and the axioms descend to homology, through homogeneous representatives
for parallel associativity.

**Free graded operads.** `Operad/FreeGraded.lean` builds the free graded operad on generators of
any arity with parities (`FreeGr`): planar trees with their leaves labelled, composed by grafting
with the Koszul sign of the vertices the grafted tree moves across, read off from the parity of
the vertices after each leaf in the preorder (`Tree.apar`, with its four grafting rules). The sign
bookkeeping is a set operad of **sign data** (orders, parities after the inputs, total parities;
`SgnData`), on which the sign of a composite is a cocycle (`SgnData.sgn_seq`, `SgnData.sgn_par`).
Twisting a linearization by sign data gives a graded operad (`SgnLin.instGrOperad`); twisting the
homogeneous operations of a graded operad gives a set operad (`SgnOp.instSetOperad`); and **graded
morphisms out of a twisted linearization are set morphisms into the twisted operations, over the
sign data** (`SgnLin.homEquiv`). So the ungraded freeness of planar trees gives **the universal
property of the free graded operad** (`FreeGr.homEquiv`): a morphism of graded operads
(`GrOperadHom`) out of it is an operation of the right parity for each generator.
`Operad/GrPresentation.lean` has ideals of graded operads, stable under the parity projections
(`GrOperadIdeal`), **quotients** (`GrOperadIdeal.instGrOperad`, parallel associativity descending
through homogeneous representatives) with their universal property, kernels, and **presented
graded operads**: a morphism out of a free graded operad modulo relators is a choice of generator
values of the right parities killing the relators (`FreeGr.presHomEquiv`).
`Operad/FreeGrSpecies.lean` has **graded linear species** (`GrSpecies`; every graded operad has an
underlying one), their morphisms and skeleton (`GrSpeciesHom.skeletonEquiv`), and **the free
graded operad on a graded linear species** (`FreeGrL`), generated by the homogeneous elements
subject to linearity and equivariance: a morphism of graded operads out of it is a morphism of
graded linear species out of the generators (`FreeGrL.homEquiv`, `FreeGrL.hom_ext`).
`Operad/GrDerivation.lean` has **the square-zero extension** of a graded operad by a parameter of
either parity (`DualExt`) and **derivations along a morphism** (`GrDer`), which are the morphisms
into the square-zero extension lifting it (`GrDer.equiv`); the differential of a dg operad is an
odd derivation, and the square of an odd derivation is an even one (`GrDer.sq`). So a derivation
out of `FreeGrL R V` is determined by its values on the generators, which can be prescribed
(`FreeGrL.der_ext`, `FreeGrL.derOf`), and an odd derivation of `FreeGrL R V` squares to zero as
soon as its square vanishes on the generators (`FreeGrL.sq_eq_zero`).

**Invariant families and their pre-Lie product.** `Operad/InvPreLie.lean` takes an operation of a
graded operad for every finite input set, compatible with the relabellings (`GrOperad.Inv`), and
plugs one family into another at every nonempty subset of the inputs (`GrOperad.Inv.star`); for
the convolution operad of a cooperad and an operad, this is the convolution product. A relabelled
composite is the composite at the splitting of the inputs by those of the inner operation
(`GrOperad.map_comp_canon`), so the associator is the sum of the terms at two disjoint subsets
(`GrOperad.Inv.assoc_eq_sum_disj`): **the product satisfies the graded pre-Lie identity**
(`GrOperad.Inv.preLie`), and the associator with an odd family twice vanishes, the terms
cancelling in pairs without dividing by two (`GrOperad.Inv.assoc_odd`). Morphisms of graded
operads preserve the product, and derivations are derivations of it
(`GrOperad.Inv.appHom_star`, `GrOperad.Inv.appDer_star`).

**Graded cooperads and the convolution operad.** `Operad/GrCooperad.lean` defines graded cooperads
(`GrCooperad`): decompositions preserving parities, with parallel coassociativity up to the super
swap `(x ⊗ y) ⊗ z ↦ σ(|y| |z|) (x ⊗ z) ⊗ y` (`sswapLast`); coaugmentations, the reduced part
`C̄ = C / R·1` (`GrCooperad.Red`) and the parity shift of a graded linear species
(`GrSpecies.Shift`). `Operad/ConvOperad.lean` builds **the convolution operad** of a graded cooperad
and a graded operad (`ConvOp`, `ConvOp.instGrOperad`): the linear maps `C A → P A`, composed by
decomposing, applying `f ⊗ g` with the Koszul sign and composing. Each axiom combines the
corresponding axioms of `C` and `P`, the Koszul signs of the parallel axioms matching
(`ConvOp.compC_assoc_par`). Composing with a morphism or a derivation of `P` is a morphism or a
derivation of the convolution operad (`ConvOp.postHom`, `ConvOp.postDer`); its invariant families are
the equivariant maps, with the convolution product.

**The cobar construction.** `Operad/Cobar.lean` builds the cobar construction `ΩC` of a coaugmented
graded cooperad: the free graded operad on the desuspension `s⁻¹ C̄` of the reduced part, with the
odd derivation extending `s⁻¹ c̄ ↦ -(ι ⋆ ι)(c)` (`Cobar.d`), where `ι : C → ΩC` is the universal
twisting morphism, an odd invariant family of the convolution operad (`Cobar.ι`). `ι ⋆ ι` vanishes
on the coaugmentation (`Cobar.star_ι_ι_unit`) and `d ∘ ι = -(ι ⋆ ι)` (`Cobar.d_ι`); as `d²` is an
even derivation, it vanishes as soon as it vanishes on the generators, where it is the associator
of `ι` with itself: **`d² = 0`** (`Cobar.d_d`), and the cobar construction is a dg operad
(`Cobar.instDGOperad`).

**Twisting morphisms and the cobar adjunction.** `Operad/Twisting.lean` defines the twisting
morphisms from a coaugmented graded cooperad to a dg operad (`Twisting`): the odd equivariant maps
vanishing on the coaugmentation and satisfying the Maurer–Cartan equation `∂α + α ⋆ α = 0`.
**Morphisms of graded operads out of the cobar construction commuting with the differentials are
the twisting morphisms** (`Cobar.homEquiv`), by composition with the universal twisting morphism:
an odd map on the generators extends to a morphism `φ`, and `d ∘ φ` and `φ ∘ d`, two derivations
along `φ`, agree on the generators exactly when the Maurer–Cartan equation holds (`Cobar.mc_iff`,
`Cobar.homOf_comm`). The universal twisting morphism satisfies the Maurer–Cartan equation
(`Cobar.ι_mc`).

**The convolution Lie algebra and twisted differentials.** `Operad/InvLie.lean` defines the
graded commutator `[q, q'] = q ⋆ q' - σ(|q| |q'|) q' ⋆ q` of invariant families of a graded operad,
on all families through their parity decompositions (`GrOperad.Inv.bracket`). It adds parities, is
graded antisymmetric and satisfies **the graded Jacobi identity** (`GrOperad.Inv.jacobi`), by the
graded pre-Lie identity; morphisms preserve it and derivations are derivations of it. For an odd
family, `[α, [α, x]] = [α ⋆ α, x]` without dividing by two (`GrOperad.Inv.bracket_bracket_odd`),
so for an odd derivation `D` with `D² = 0` and `D α + α ⋆ α = 0`, **the twisted differential
`D + [α, -]` squares to zero** (`GrOperad.Inv.twD_twD`): for a twisting morphism, this is the
twisted convolution complex (`Twisting.twD_twD`). When `2` is invertible, the Maurer–Cartan
equation reads `∂α + ½ [α, α] = 0` (`Twisting.mc_bracket`).

**The deformation complex of a morphism.** `Operad/DeformationComplex.lean` takes a presented
operad `P = T(E)/(r)` over a field, a dg operad `Q` and a morphism `φ : P → Q` with values in the
cycles of `Q`. The composite of a twisting morphism with a morphism of dg operads is a twisting
morphism (`Twisting.map`), so `φ ∘ κ : P^¡ → Q` is one (`Koszul.twistingOf`), and **the
deformation complex** `Def(φ) = Hom_𝔖(P^¡, Q)` with the differential `∂ + [φ κ, -]`
(`Koszul.Def`, `Koszul.defD`) is a complex (`Koszul.defD_defD`), with cohomology `Koszul.DefH`;
for the identity of `P` it is the deformation complex of `P`, with differential `[κ, -]`
(`Koszul.defDOperad_apply`). A derivation `D` along a morphism `f` satisfies
`D (q ⋆ q') = D q ⋆ f q' ± f q ⋆ D q'` on invariant families (`GrOperad.Inv.appDerAlong_star`,
`ConvOp.postDerAlong`), so the cochain `D ∘ κ_T` of a derivation of `T(E)` along `T(E) → Q`
(`Koszul.ofDerT`) has bracket `±D ∘ (κ_T ⋆ κ_T)` with `φ κ` (`Koszul.bracket_ofDerT`). For
quadratic relators over a field of characteristic zero, without generators without inputs,
`κ_T ⋆ κ_T` maps `P^¡` onto the relations, so that bracket vanishes exactly when `D` vanishes on
the relators (`Koszul.bracket_ofDerT_eq_zero_iff`): **the cocycles of weight one are the
derivations of `P` along `φ`** (`Koszul.derEquiv`, `Koszul.ofDerT_injective`). The coboundaries
of weight one are the inner derivations (below).

**Lifts of a morphism and their obstructions.** `Operad/TruncOperad.lean` constructs, for a
graded operad `Q`, the power series `Q[[t]]` with the Cauchy product (`PowOp`) and the truncated
polynomials `Q[t]/tⁿ⁺¹` (`TruncOp`), with their coefficients (`TruncOp.coef`,
`TruncOp.coef_comp`), the truncations (`TruncOp.trunc`) and, over a dg operad, the differential
(`TruncOp.dDer`). The coefficients of a convolution product are the Cauchy product of the
coefficients (`CoefSys.coefI_star`, in `Operad/ConvCoef.lean`). `Operad/InvObstruction.lean`
has the obstruction in the Lie algebra of invariant families: for odd families `x₀, …, xₙ` whose
square `∑ tᵏ xₖ ⋆ ∑ tᵏ xₖ` vanishes up to order `n`, the coefficient of order `n + 1` is a
cocycle (`GrOperad.Inv.LiftSeq.twD_obstruction`), and the sequence extends by `y` exactly when
`[x₀, y]` is minus that coefficient (`GrOperad.Inv.LiftSeq.sq_update_eq_zero_iff`).
`Operad/DeformationLift.lean` applies this to a lift `φ̃ : P → Q[t]/tⁿ⁺¹` of `φ` with values in
the cycles (`Koszul.Lift`). For quadratic relators over a field of characteristic zero, without
generators without inputs, the morphisms out of `P` are the morphisms out of `T(E)` whose
cochain has convolution square zero (`Koszul.homEquivMC`), the obstruction of a lift is a
cocycle of `Def(φ)` (`Koszul.Lift.defD_obstruction`), and **a lift extends to `Q[t]/tⁿ⁺²`
exactly when its obstruction is minus the differential of a cochain of weight one with values in
the cycles** (`Koszul.Lift.extends_iff_defD`, `Koszul.Lift.extend`). The cochains are graded by
parity only, so the vanishing of the class of the obstruction is stated through the cochains of
weight one.

**The deformation complex and the two-cochains of the operad.**
`Operad/DeformationCompare.lean` compares `Def(φ)`, for `φ` with values in a symmetric operad
`P` in modules, with the two-cochains of `P` of `Deformation.lean`. A two-cocycle `ω` of `P`
has the cochain `ω(φκ, φκ)`, the convolution of `ω` with two copies of `φ κ`
(`Koszul.cochainOf`, `Koszul.cochainOf_apply`). It is a cocycle of `Def(φ)`
(`Koszul.defD_cochainOf`), and the cochain of `δψ` is `-d(ψ ∘ φκ)`
(`Koszul.cochainOf_coboundary`); for a derivation `D` of `P`, `D ∘ φκ` is a cocycle
(`Koszul.defD_postEndo_derivation`). **The two obstructions agree**
(`Koszul.obstruction_trivLift`): a trivialization up to order `N` of the trivial formal
deformation of `P` is a morphism `P → P[t]/tᴺ⁺¹`, its composite with `φ` is a lift of `φ`
(`Koszul.trivLift`), and the obstruction of the lift is the cochain of the obstruction cocycle
of `FormalDeformation.lean`. The proofs go through square-zero extensions of graded operads
split as species (`Operad/SqZeroExt.lean`): the deformed operad `P_ω → P` is one
(`SqZeroExt.ofCocycle`), an extension `Q̂ → Q` gives one of convolution operads
(`SqZeroExt.conv`), and its cochain on an odd family of square zero is closed for the bracket
with the family (`SqZeroExt.bracket_res`), by the associativity of the product of odd families
in `Hom(C, Q̂)`. The map induced on cohomology is not shown to be injective or surjective, and
the formal deformations other than the trivial one are not compared.

**Inner derivations as coboundaries.** `Operad/DeformationInner.lean` defines the inner
derivation `[D, x] = D ∘ x - σ(p |x|) ∑_a x ∘_a D` of an operation `D` of parity `p` with one
input (`GrOperad.adL`), a derivation of parity `p` (`GrOperad.adDer`); the odd case is
`GrOperad.innerL`. For an invariant family `Θ` concentrated in arity one, the bracket with `Θ`
is the inner derivation of its operation on the nonempty sets
(`GrOperad.Inv.bracket_arityOne`), and in a convolution operad the inner derivation of `ε θ`,
the counit followed by `θ`, is the inner derivation of `θ` after the maps (`ConvOp.adL_unitC`).
So the cochain of weight zero `θ ε` of an operation `θ` of `Q` with one input (`Koszul.ofUnit`)
has the differential `(dθ) ε - σ(|θ|) [θ, -] ∘ φ ∘ κ` in `Def(φ)` (`Koszul.defD_ofUnit`): **the
coboundaries of weight one are the cochains of the inner derivations** `[θ, -] ∘ φ` of `P`
along `φ`, for the cycles `θ` (`Koszul.defD_ofUnit_of_closed`). This is for generators with at
least one input over a field of characteristic zero: the product of invariant families has no
term on the empty set. The quotient of the derivations of `P` along `φ` by the inner ones is not
formed.

**Inner derivations, dg endomorphism operads and homotopy algebras.** `Operad/InnerDer.lean`
defines, for an odd operation `D` with one input of a graded operad, the inner derivation
`[D, x] = D ∘ x - σ(|x|) ∑_a x ∘_a D` (`GrOperad.innerL`): a derivation of the compositions
(`GrOperad.innerDer`), by sequential and parallel associativity, which squares to zero when
`D ∘ D = 0` (`GrOperad.innerL_innerL`), the terms `(x ∘_a D) ∘_b D` cancelling in pairs; so the
graded operad is a dg operad (`GrOperad.innerDG`). For a **dg super module** `V` (`DGSuperMod`),
the differential of `V` is such an operation of `End_V`, which is thus **a dg operad**
(`EndGr.instDGOperad`) with the differential `∂f = d ∘ f - σ(|f|) ∑_a f ∘_a d`. A **homotopy
algebra** over the cobar construction of a coaugmented graded cooperad `C` is a morphism of dg
operads `ΩC → End_V` (`HoAlgebra`), and these are **the twisting morphisms `C → End_V`**
(`HoAlgebra.equivTwisting`).

**The graded decomposition cooperad.** `Operad/GrDecCooperad.lean` makes the twisted linearization
of a set operad with finite factorizations and sign data a **graded cooperad**
(`SgnLin.instGrCooperad`): an operation decomposes as the signed sum of its factorizations,
`Δᵢ x = ∑_{p ∘ᵢ q = x} σ(sgn i p q) p ⊗ q`, and every axiom is the corresponding axiom of the set
operad on coefficients (`SgnLin.decompT_apply`), together with the cocycle conditions of the sign,
the parallel one matching the Koszul sign of the super swap. When the units only factor into units,
the unit is a coaugmentation (`SgnLin.instCoaug`); so **the free graded operad on generators of
any arity is a coaugmented graded cooperad** (`FreeGr.instUnitFact`), decomposing a planar tree as
the signed sum of its cuts.

**Coideals and quotients of graded cooperads.** `Operad/GrCoideal.lean` defines morphisms of graded
cooperads (`GrCooperadHom`) and coideals (`GrCoideal`): submodules stable under the parity
projections and the relabellings, killed by the counit, whose decompositions lie in
`J ⊗ C + C ⊗ J`, the kernel of the tensor square of the projection by right exactness. **The
quotient by a coideal is a graded cooperad** (`GrCoideal.instGrCooperad`), the projection a morphism
(`GrCoideal.projHom`), and a coaugmentation descends (`GrCoideal.instCoaug`).

**Relabelling trees and signed-basis morphisms.** `Operad/TreeRelabel.lean` relabels the vertices
of planar trees (`Tree.relabel`): cuts lift along relabelling and are determined by the relabelling
of their outer parts, so relabelling the regular operad of trees is **bijective on factorizations**
(`FreeReg.relabel_fact`, `FreeReg.relabel_fact_unique`); and the regular operad of trees is generated
by its corollas (`FreeReg.induction`). `Operad/GrSubst.lean` shows that **a morphism of graded
operads sending basis elements to signed basis elements along a morphism bijective on
factorizations is a morphism of the graded decomposition cooperads** (`SgnBasMor.decomp_app`), and
builds such morphisms out of free graded operads from signed basis values on the generators,
through the set operad of signed basis elements (`SgnBas`, `FreeGr.SBVal.sbm`).

**The cut cooperad of a free graded operad on a graded linear species.** `Operad/CofreeGrL.lean`
shows that **the linearity relations generate a coideal** of the graded decomposition cooperad
(`FreeGrL.linCoideal`), so the free graded operad `FreeGrL R V` on a graded linear species is a
coaugmented graded cooperad (`FreeGrL.instGrCooperad`, `FreeGrL.instCoaug`), decomposing a tree with
vertices decorated by `V` by cutting it. Each relation is a combination `∑ₖ λₖ σₖ·gₖ` of
relabelled generators (`RelComb`); substituting it for a marked vertex of a tree with one mark is
the combination of the substitutions of its terms (`RelComb.subst_bas`), each a morphism of
decomposition cooperads, since it relabels the vertices after an automorphism relabelling the inputs
of the mark (`RelComb.term_decomp`). In every cut the mark lies in exactly one part, so these
substitutions decompose into `I ⊗ C + C ⊗ I` (`RelComb.decomp_subst_mem`) and are killed by the
counit (`RelComb.counit_subst`); and they span an ideal containing the relations
(`substIdeal`, `FreeGrL.span_le_substIdeal`).

**Subcooperads and the Koszul dual cooperad.** `Operad/GrSubCooperad.lean` defines subcooperads of
graded cooperads (`GrSubCooperad`): sums of subcooperads are subcooperads, so every family of
submodules contains a largest subcooperad (`GrSubCooperad.cogen`), and over a field a subcooperad
is a graded cooperad (`GrSubCooperad.instGrCooperad`), coaugmented when it contains the
coaugmentation (`GrSubCooperad.coaug`); precomposing with a morphism of cooperads is a morphism of
convolution operads (`ConvOp.preHom`). `Operad/GrKoszulDual.lean` builds, for generators `E` of any
arity and relators `r` presenting `P = T(E)/(r)` (`Koszul.Pres`), the desuspension map
`κ_T : T^c(sE) → T(E)` out of the cut cooperad (`Koszul.kapT`), the `ε`-part of the morphism into
the square-zero extension by an odd parameter sending `sv` to `εv`, and **the Koszul dual
cooperad** `P^¡` (`Koszul.Dual`): the largest subcooperad of `T^c(sE)` on which `κ_T ⋆ κ_T` lands in
the ideal of the relators (`Koszul.dualSub`, `Koszul.le_dualSub`), for quadratic relators over a
field of characteristic zero the cooperad `C(sE, s²R)` (`Koszul.dualSub_eq_coquadSub`, below). It
contains the generators `sE` (`Koszul.ι_mem_dual`, through the
subcooperad of trees with at most one vertex, `FreeGrL.wtOneSub`). **The Koszul twisting morphism**
`κ : P^¡ → P` (`Koszul.kappa`) satisfies the Maurer–Cartan equation (`Koszul.mc_kappa`), so the
cobar adjunction gives **the morphism of dg operads `ΩP^¡ → P`** (`Koszul.cobarMor`), and `P` is
Koszul when it is a quasi-isomorphism (`Koszul.IsKoszul`); graded operads are dg operads with the
zero differential (`ZeroDG`).

**The bar construction.** `Operad/TreeMerge.lean` merges the ends of an edge of a planar tree by a
merge function on the labels (`MergeFn`, `Tree.mgraft`) and contracts the edges of trees
(`Tree.contr`), with the signs of the bar construction (`Tree.contrSgn`). For a merge function
adding the parities plus one, `Operad/BarDiff.lean` defines on the free graded operad **the bar
differential** (`FreeGr.barD`), the signed sum of the contractions of the edges of a tree, and
merge-composition (`FreeGr.mcomp`): the bar differential is odd, equivariant, killed by the counit,
**a coderivation of the cut cooperad** (`FreeGr.decomp_barD`), and a derivation of the compositions
up to merge-composition (`FreeGr.barD_comp`). `Operad/BarMerge.lean` proves the laws of
merge-composition with the compositions; `Operad/BarDescent.lean` shows that **the bar differential
preserves the ideal generated by relations compatible with merging** (`FreeGr.RelHyp`,
`FreeGr.barD_mem`), and `Operad/BarSquare.lean` that **its square lands in any ideal making the
merge function associative** in series and in parallel (`FreeGr.AssocHyp`, `FreeGr.barD_barD_mem`),
by a planar induction on the number of vertices. `Operad/DGCooperad.lean` defines dg cooperads and
their morphisms (`DGCooperad`, `DGCooperadHom`). `Operad/Bar.lean` builds **the bar construction**
`B(P, I)` of a graded operad relative to an ideal (`BarCoop`): the cut cooperad on the suspension
`s I`, with the merge `s a ⊛ᵢ s b = (-1)^{|a|} s (a ∘ᵢ b)` in the positions of the merged vertex
(`barMerge`). The merge is compatible with the linearity relations (`barMerge_relHyp`) and
associative modulo them, by the associativity of `P` in positions (`assoc_seq_pos`,
`assoc_par_pos`, `barMerge_assocHyp`), so **the bar construction is a dg cooperad**
(`Bar.instDGCooperad`, `Bar.d_d`), its differential killing the coaugmentation (`Bar.d_one`).

**Twisting morphisms out of dg cooperads and the bar–cobar counit.** `Operad/TwistingDG.lean`
shows that precomposing with the differential of a dg cooperad, with the Koszul sign, is an odd
derivation of the convolution operad (`ConvOp.preDer`), and defines **twisting morphisms out of a
dg cooperad** (`TwistingDG`), satisfying `d ∘ α + α ∘ d + α ⋆ α = 0`, **the cobar construction of
a dg cooperad**, with differential extending `s⁻¹ c̄ ↦ -(ι ⋆ ι)(c) - s⁻¹ (d c)‾`, a dg operad
(`CobarDG.d_d`, `CobarDG.instDGOperad`), and **its cobar adjunction** (`CobarDG.homEquiv`).
`Operad/BarCobar.lean` builds **the universal twisting morphism** `π : B(P, I) → P`, the
projection onto the cogenerators desuspended (`Bar.pi`): it satisfies the Maurer–Cartan equation
`π ∘ d + π ⋆ π = 0` when `I` has no operations without inputs (`Bar.mc_pi`), both terms seeing
only the composites of two corollas, merged by the bar differential and composed by the
convolution square at the unique splitting by the inputs of the inner corolla
(`Bar.piL_barD_corollas`, `Bar.star_piF_corollas`). By the cobar adjunction it gives **the
counit of the bar–cobar adjunction**, the morphism of dg operads `ΩB(P, I) → P` (`Bar.counit`).
Conversely, a morphism of coaugmented dg cooperads `f : C → B(P, I)` gives the twisting morphism
`π ∘ f` (`Bar.twistingOfHom`). `Operad/BarAdjunction.lean` proves **the bar side of the
adjunction**: on a conilpotent coaugmented dg cooperad `C`, the coaugmented morphisms of dg
cooperads `C → B(P, I)` are the twisting morphisms `C → P` with values in `I` (`Bar.homEquiv`,
`Bar.homEquivField` over a field of characteristic zero), and with the cobar adjunction
**`Hom(ΩC, P) ≅ Tw(C, P) ≅ Hom(C, B(P, I))`** (`Bar.barCobarEquiv`). The defect `d ∘ f - f ∘ d` of
a morphism of graded cooperads `f : C → B(P, I)` is a coderivation along `f`, and a coderivation
into the cut cooperad is determined by its cogenerator part: **`π ∘ d ∘ f = π ∘ f ∘ d` implies
`d ∘ f = f ∘ d`** (`Bar.d_app_eq_app_d`, through `ConvOp.toLin_star_d_sub_mem`); `π` is the
cogenerator part desuspended (`Bar.piL_eq_val_genCoef`) and `π ∘ d ∘ f = -(π f) ⋆ (π f)`
(`Bar.piL_d_app_eq`), so `f` commutes with the differentials when `π ∘ f` satisfies the
Maurer–Cartan equation (`Bar.app_d_of_mc`); a twisting morphism with values in `I` lifts through
the universal property of the cut cooperad (`Bar.exists_dgHom`), and a morphism into the bar
construction is determined by `π ∘ f` (`Bar.dgHom_ext`). The bijection is natural: in the
cooperad by `Bar.twOfHom_comp`, in the operad by `Bar.mapHom` and `Bar.piL_mapHom`,
`π ∘ B(φ) = φ ∘ π`. The ring is a `ℚ`-algebra, `I` has no operations without inputs, in each arity
the reduced cooperations or the operations of `I` form a projective module, and `P` carries the
zero differential.

**The bar–cobar resolution.** A **merge structure** on a graded linear species composes
homogeneous elements at an input, adding the parities plus one; its bar differential and its
merge-composition descend to the free graded operad (`Operad/MergeSp.lean`). Composing in the cut
cooperad `C = FreeGrL R V` gives a merge structure on the generators `s⁻¹ C̄` of the cobar
construction `ΩC` (`cobarMerge`, `Operad/CobarMerge.lean`), whose bar differential `h` contracts
the edges of the outer trees (`Cobar.hM`), while the cobar differential `d` cuts the inner trees,
the convolution square on a tree being a sum over its vertices (`FreeGr.star_bas`,
`Operad/CutStar.lean`; `Cobar.d_ιL_bas`, `Operad/BarCobarRes.lean`). **The commutator of `d` and
the merge is the composite of the parts without unit component** (`Cobar.xiM_eq`,
`Operad/CobarMergeComm.lean`, `Operad/CobarHomotopy.lean`), and with the even derivation `E`
counting the vertices of the trees decorating the generators (`Cobar.wtΩ`), **the contraction
identity `d h + h d = E - (1 - ε)`** holds (`Cobar.dh_hd`, `Operad/CobarContraction.lean`). Over a
`ℚ`-algebra, `ΩC` is the direct sum of the weight spaces of `E` (`Cobar.isInternal_wt`), `E`
commutes with `d` (`Cobar.d_wtΩ`), the weights zero and one are the units and the generators of
the corollas, and an acyclicity criterion by weights (`exists_eq_D_of_weights`) shows that **a
cycle of `d - δ`, for an inner differential `δ` lowering the weight, killed by a map injective on
the weights at most one, is a boundary** (`Cobar.exists_sub_eq`, `Operad/CobarWeight.lean`).
For the bar construction, the differential of `ΩB(P, I)` is `d - δ` with `δ` contracting the
edges of the inner trees (`Bar.δI`, `Bar.wtD_d`), which gives **Theorem A, the bar–cobar
resolution**: over a `ℚ`-algebra, for a graded operad `P = R 1 ⊕ I` augmented by an ideal
without operations without inputs, with a free unit, **the counit `ΩB(P, I) → P` is a
quasi-isomorphism** (`Bar.homologyEquiv`, `Bar.exists_d_eq_of_counit_eq_zero`,
`Bar.exists_cycle_counit_eq`, `Operad/BarCobarQIso.lean`).

**The Koszul criterion.** Over a field of characteristic zero, comparing the filtrations of free
graded operads by the number of vertices (`FreeGrL.CompareData`, `Operad/FreeGrCompare.lean`)
shows that **the cobar construction preserves and reflects quasi-isomorphisms of reduced
coaugmented dg cooperads**: `Ωf` is a quasi-isomorphism iff `f` is one in the arities at least
two (`CobarDG.map_bijective_iff`, and `CobarZero.map_bijective_iff` for a source with the zero
differential, `Operad/CobarQIso.lean`). The cut cooperad is functorial (`FreeGrL.mapCoop`,
`Operad/CutFunctor.lean`). An element with at least `k ≥ 2` vertices whose convolution square has
weight at least `k + 1` has at least `k + 1` vertices (`Cobar.mem_vxGe_succ`,
`Operad/CofreeVanish.lean`), so a morphism into the bar construction whose composite with `π` is
killed by the differential is a morphism of dg cooperads (`Bar.d_app_eq_zero`,
`Operad/BarWeights.lean`). The same argument shows that a morphism of graded cooperads into the cut
cooperad on a graded linear species `V` without elements without inputs is determined by its
composite with the coefficient of the generators, for any graded cooperad `C`
(`FreeGrL.app_eq_of_genCoef₀`, `FreeGrL.app_eq_of_genCoef`), and `Operad/CutCofree.lean` proves
**the universal property of the cut cooperad**: over a `ℚ`-algebra, for `V` reduced and a graded
cooperad `C` such that in each arity `k ≥ 2` the module `C (Fin k)` or the module `V (Fin k)` is
projective, as over a field, the morphisms of graded cooperads `C → T^c(V)` are the morphisms of
graded linear species `C → V`, and for a coaugmented `C` those from the reduced part `C̄ → V`
(`FreeGrL.cofreeHomEquiv'`, `FreeGrL.cofreeHomEquivRed'`, `FreeGrL.existsUnique_lift'`, and
`FreeGrL.cofreeHomEquiv` for `C` projective in every arity). The
morphism is built by transposition: a morphism of graded operads from the free graded operad on
the homogeneous generators to the scalar-valued convolution operad of `C`, given by a lift of
`φ : C → V` to the generators weighted by `1 / k!`, assigns each tree a functional on `C`, twisted
by the sign `σ(C(n, 2))` of its `n` odd vertices to absorb the Koszul sign of the convolution
product (`FreeGr.coefF_comp`), and these functionals are the coefficients of a morphism of graded
cooperads (`FreeGr.ofCoef`, `FreeGrL.lift`). For `V` with elements of one input but none without
inputs, `Operad/CutCofreeConil.lean` defines the graded coradical filtration and conilpotence
(`GrCooperad.filt`, `GrCooperad.Conilpotent`) and proves that for a conilpotent coaugmented `C`,
the reduced cooperations or the elements of `V` projective in each arity, the coaugmented morphisms
`C → T^c(V)` are the morphisms `C̄ → V` (`FreeGrL.cofreeHomEquivConil`,
`FreeGrL.existsUnique_liftConil`). `Operad/CutLift.lean` removes the projectivity hypothesis:
**for a conilpotent coaugmented `C` over a `ℚ`-algebra, the coaugmented morphisms `C → T^c(V)`
are the morphisms `C̄ → V`** (`FreeGrL.cofreeHomEquivCut`, `FreeGrL.existsUnique_liftCut`). The
lift is built in `T^c(V)`: its components solve `(n - 1) fₙ = ∑ fₐ ⋆ f_b` in the convolution
operad (`CutLift.fN`), their images in the cobar construction `Ω T^c(V)` satisfy the
Maurer–Cartan equation by the contraction of the bar–cobar resolution (`CutLift.appDer_τ`), and
the equation gives back the decompositions because the coefficients of the cuts of a free graded
operad read its trees with two vertices (`FreeGrL.cutCoef_sum_twoVertex`,
`Operad/FreeGrTwoVertex.lean`; `CutCobar.tw2_inj`, `Operad/CutCobar.lean`, which names the cobar
construction of the cut cooperad as one constant). A morphism of species commuting with the
decompositions at the splittings of the inputs commutes with all of them
(`GrCooperad.decomp_app_of_split`, `Operad/GrCooperadSplit.lean`). For a species with elements
without inputs, `Operad/CutUnique.lean` proves that **two morphisms of graded cooperads into
`T^c(V)` with the same coefficient of the generators agree, for any graded linear species `V`**
(`FreeGrL.app_eq_of_genCoef_any`): the cuts of a tree, the empty set of inputs included, are its
vertices other than the root (`FreeGr.card_cuts`), so grafting the two parts of the cuts
multiplies a tree with `n` vertices by `n - 1` (`FreeGrL.euler_eq`), and the difference of two
such morphisms has values with arbitrarily many vertices. With `FreeGrL.liftConil`, which has no
hypothesis on the elements without inputs, **the universal property holds for any species**, for
a conilpotent coaugmented cooperad with the projectivity hypothesis
(`FreeGrL.cofreeHomEquivConilAny`, `FreeGrL.existsUnique_liftConilAny`). Existence for a species
with elements without inputs and neither side projective is open: `Operad/CutLift.lean` goes
through the convolution square, a sum over the nonempty sets of inputs. For quadratic data `(E, r)` without generators with at most one
input, **the comparison morphism `i : P^¡ → B(P, I)` commutes with the differentials**
(`Koszul.d_toBar`, `Operad/KoszulBar.lean`), `ΩP^¡ → P` is the counit after `Ωi`
(`Koszul.counit_comp`), and with Theorem A this gives **the Koszul criterion: `P` is Koszul iff
`P^¡ → B(P, I)` is a quasi-isomorphism in the arities at least two** (`Koszul.isKoszul_iff`,
`Operad/KoszulCriterion.lean`).

**Quadratic data.** `Operad/KoszulQuadratic.lean` spans the weight `n` part `T(V)^{(n)}` by the
trees with `n` vertices (`FreeGrL.wtEqL`, `FreeGrL.iSup_wtEqL`), additive under decomposition
(`FreeGrL.decomp_mem_wtEqL`), and calls relators **quadratic** when they lie in `T(E)^{(2)}`
(`Koszul.IsQuadratic`), with relations `R` the graded subspecies they generate (`Koszul.relSp`).
Over a field of characteristic zero, where the vertex count splits `T(E)`: **the weight two part
of the ideal is `R`** (`Koszul.ideal_inf_vx_two`), `R` plus the trees with at least three vertices
being an ideal (`Koszul.quadIdeal`); the desuspension map vanishes off the trees with one vertex
(`Koszul.kapL_vx`), so **`κ_T ⋆ κ_T` only sees the trees with two vertices**
(`Koszul.star_wtEqL`) and sends them into `T(E)^{(2)}` (`Koszul.star_mem_vx`). The corelations
`s²R` are the trees with two vertices that `κ_T ⋆ κ_T` sends into `R` (`Koszul.coRel`), and
`C(sE, s²R)` is the largest subcooperad of `T^c(sE)` killed by the projection onto
`T^c(sE)^{(2)}/s²R` (`Koszul.coquadSub`). **For quadratic relators `P^¡ = C(sE, s²R)`**
(`Koszul.dualSub_eq_coquadSub`, through `Koszul.admissible_eq`), and the trees with two vertices
of `P^¡` are corelations (`Koszul.dual_inf_wtEqL_le`). `Operad/KoszulCorel.lean` proves the
converse, **`s²R ⊆ P^¡`** (`Koszul.coRel_le_dual`): the trees with at most one vertex and the
corelations form a subcooperad (`Koszul.coRelSub`), a corelation decomposing into a unit tensored
with a relabelled corelation on either side, by the counit laws, plus parts with one vertex on
each side; so **`P^¡ ∩ T^c(sE)^{(2)} = s²R`** (`Koszul.dual_inf_wtEqL`). When `E` has no elements
without inputs, **`κ_T ⋆ κ_T` is a bijection `T^c(sE)^{(2)} ≃ T(E)^{(2)}`** (`Koszul.starEquiv`,
`Koszul.bijOn_starKap`), so **`s²R` is the image of `R` under its inverse, and `s²R ≅ R`**
(`Koszul.map_coRel`, `Koszul.coRelEquiv`). The proof compares with the cobar construction: `T(E)` is a retract of
`ΩT^c(sE)` (`Koszul.kapHom_lamHom`), the retraction sends `ι ⋆ ι` to `κ_T ⋆ κ_T`
(`Koszul.kapHom_ιι`), and the contraction identity `d h + h d = E - (1 - ε)` makes `ι ⋆ ι = -d ∘ ι`
injective on the trees with two vertices and the image of a tree with two vertices of `T(E)` the
boundary of a generator (`Koszul.eq_zero_of_starKap_eq_zero`, `Koszul.exists_starKap`). The
hypothesis is needed: the convolution product sums over the decompositions whose inner operation
has inputs, so `κ_T ⋆ κ_T` vanishes on a tree with two vertices whose top vertex has no inputs.

**Graded composite products and root decompositions.** `Operad/GrComposite.lean` builds **the
graded composite** `M ∘ N` of graded linear species: generators `m ⊗ (y_a)_a` with an order in
which the inner operations are read, modulo multilinearity, relabelling the outer and the inner
inputs, and reordering the inner operations at the Koszul sign (`GrComposite`,
`GrComposite.instGrSpecies`), with leaf maps applying an endomorphism of `N` to one inner operation
at a time (`GrComposite.leafMap`). For a graded operad `C`, **`V ∘ C` is a right `C`-module**:
composing at an input composes into the inner operation owning it, with the Koszul sign of moving
across the inner operations read after it (`GrComposite.act`, `Operad/GrCompAct.lean`), equivariant,
unital, and sequentially and parallel associative (`GrComposite.map_act`,
`GrComposite.map_act_one`, `GrComposite.map_act_seq`, `GrComposite.map_act_par`). With the left
action through an augmentation this gives **the square-zero extension** `C ⋉ (V ∘ C)`, a graded
operad (`GrComposite.SqExt.instGrOperad`, `Operad/GrRoot.lean`), and the morphism
`T(W) → T(W) ⋉ (W ∘ T(W))` sending a generator `w` to `(w, w ⊗ (1, …, 1))` gives **the root
decomposition** `ρ : T(W) → W ∘ T(W)` of the free graded operad, with
`ρ(x ∘ᵢ y) = ρ(x) ◁ᵢ y + ε(x) ρ(y)` (`FreeGrL.root`, `FreeGrL.root_comp`,
`Operad/FreeGrRoot.lean`). **Total composition** in a graded operad `M ∘ P → P`
(`GrComposite.total`, `Operad/GrTotal.lean`) applies May's total composition to the homogeneous
operations with sign data, a set operad: the composite does not depend on the sign data of the
inserted operations beyond their parities, and changing the order of the inner operations costs the
Koszul sign of the reordering; it is **a morphism of right modules**, `μ(ω ◁ᵢ z) = μ(ω) ∘ᵢ z`
(`GrComposite.total_act`). `V ∘ C` **is generated by the corollas under the action**
(`GrComposite.induction_act`, `Operad/GrCompSpan.lean`), so **grafting** `G : W ∘ T(W) → T(W)` is
inverse to the root decomposition: `ρ ∘ G = 1` and `G ∘ ρ = 1 - ε` (`FreeGrL.root_graft`,
`FreeGrL.graft_root`, `Operad/FreeGrGraft.lean`).

**Twisted composite products and the Koszul complex.** For a graded cooperad `C`, an augmented
graded operad `P` and an invariant family `β` of the convolution operad, **the twisted
differential** `d_β` of `C ∘ P` is the extension of `cor ⋆ β` by the total composition of
`P ⋉ (C ∘ P)`, a morphism of right `P`-modules (`GrComposite.twD`, `GrComposite.twF_act`,
`Operad/GrTwisted.lean`), with `d_α ∘ d_α` the extension of `cor ⋆ (α ⋆ α)`
(`GrComposite.twD_sq`); `d_β` is the same for every augmentation of `P`
(`GrComposite.twD_indep_aug`), which builds the square-zero extension and nothing else. **No
augmentation is needed**: the free graded operad `T(P)` on `P` is augmented, a morphism of right
modules along the evaluation `T(P) → P` does not see the inner operations beyond their images
(`GrComposite.factor_map₂`), and so `d_{ι ∘ β}` of `C ∘ T(P)` descends to a twisted differential
of `C ∘ P` for every graded operad `P` (`GrComposite.twD'`, `GrComposite.twD'_eval`,
`Operad/GrTwistedFree.lean`), a morphism of right `P`-modules, equal to `twD ε β` for every
augmentation `ε` (`GrComposite.twD'_eq`), with `twD' α ∘ twD' α = twD' (α ⋆ α)` for an odd `α`
(`GrComposite.twD'_sq`). For a dg operad `P`, **the twisted composite product `C ∘_α P`** has the
differential `D_α = d_α + (1 ∘' d_P)`, squaring to zero for a twisting morphism
(`GrComposite.twDiff`, `GrComposite.twDiff_sq`, `Operad/GrTwistedDG.lean`, with the Leibniz rule
of `1 ∘' d_P` against the action, `Operad/GrLeafAct.lean`; for any `P`, `GrComposite.twDiff'`,
`GrComposite.twDiff'_sq`, `GrComposite.twDiff'_eq`). For a reduced cooperad, **`C ∘_ι ΩC`
is acyclic**: `h = (s ∘ 1) ∘ ρ ∘ (ε ∘ 1)` is a contracting homotopy onto the unit
(`GrComposite.cobar_contraction`, `GrComposite.cobar_acyclic`, `Operad/GrTwistedCobar.lean`).
Over a field of characteristic zero, with the graded commutator `[1 ∘' a, 1 ∘' b] = 1 ∘' [a, b]`
(`GrComposite.leafMap_comm`) and equivariant splittings, `1 ∘ g : M ∘ N → M ∘ N'`, with the
differentials at the inner operations, is a quasi-isomorphism when `g` is one
(`GrComposite.qiso_leaf`, `Operad/GrLeafKunneth.lean`); filtering by the number of inputs of
the outer cooperation, which the twisted differential lowers, gives **the comparison lemma**: for
a morphism `g : P' → P`, `1 ∘ g : C ∘_β' P' → C ∘_β P` is a quasi-isomorphism in arity `S` when
`g` is one in the arities at most `|S|` (`GrComposite.TwCompareData.qiso`,
`Operad/GrTwistedCompare.lean`), and **`g` is a quasi-isomorphism as soon as `1 ∘ g` is one**
(`GrComposite.TwCompareData.qiso_converse`, `Operad/GrTwistedConverse.lean`); both hold for
twisted differentials given as linear maps lowering the number of outer inputs
(`GrComposite.TwCompareGen.qiso`, `GrComposite.TwCompareGen.qiso_converse`). So: **the
fundamental theorem of twisting morphisms**, for a reduced cooperad `C` and a dg operad `P`
without operations without inputs, a morphism `f : ΩC → P` is a quasi-isomorphism iff
`1 ∘ f : C ∘_ι ΩC → C ∘_α P` is one, **for every such `P`, augmented or not**
(`Cobar.fundamental'`, `Operad/KoszulComplex.lean`), the differential of `C ∘_α P` being
`GrComposite.twDiff'`; the forms taking an augmentation of `P`, with the same differential, are
`Cobar.fundamental` and `Cobar.fundamental_of_nonempty`. And for quadratic data without
generators with at most one input
presenting `P` with a free unit, augmented by the coefficient of the unit (`Koszul.presAug`),
**the Koszul complex criterion: `P` is Koszul iff the Koszul complex `P^¡ ∘_κ P` is acyclic in the
arities at least two** (`Koszul.isKoszul_iff_acyclic`).

**Homotopy algebras over a quadratic operad.** A `P∞`-algebra on a dg super module `V` is an
algebra over `ΩP^¡`, a twisting morphism `P^¡ → End_V` (`Koszul.PInfAlgebra`). Every dg
`P`-algebra is one, by restriction along `ΩP^¡ → P`, with twisting morphism `φ ∘ κ` sending a
generator `sv` to the operation `φ(v)`, and faithfully (`Koszul.DGAlgebra.toPInf`,
`Koszul.DGAlgebra.toPInf_gen`, `Koszul.DGAlgebra.toPInf_injective`, `Operad/PInfinity.lean`).

**`Ass∞`-algebras are `A∞`-algebras.** Over a field of characteristic zero, the Koszul dual
cooperad of `Ass` is **the cooperad of signed linear orders** `OrdCo K`: the twisted
linearization of the nonempty linear orders with the sign data of the planar binary trees
(`NOrd.sgnD`, `Operad/OrdCooperad.lean`), mapped to `T^c(sE)` by the universal property of the
cut cooperad, into `Ass^¡` since its image satisfies the corelations of `Ass`
(`OrdCo.toDual`, `OrdCo.star_kapO_mem_ideal`, `Operad/OrdCut.lean`), injectively
(`OrdCo.toCut_injective`), and onto by dimensions: `dim P^¡(Fin n)` is at most the dimension of
the top homology of the shuffle bar complex, for binary quadratic data
(`ShuffleBarSym.finrank_dual_le`, `Operad/KoszulDualKD.lean`), which is `n!` for `Ass`
(`OrdCo.toDual_bijective`, `Operad/OrdDual.lean`). The invariant families on `OrdCo K` are the
families of operations at the standard orders (`OrdCo.invEquiv`), and the convolution product
at a standard order is a sum of planar terms (`NOrd.star_std`, `Operad/OrdStar.lean`,
`Operad/OrdTwisting.lean`). In the endomorphism operad of a super module these are, after the
décalage, the composites of the bar convention (`PInfAss.sign_core`, `PInfAss.sv_star`), the
differential is the commutator with the family of the differential (`PInfAss.d_famOf`), and
the Maurer–Cartan equation is the `A∞` relation (`PInfAss.mc_iff_tstar`,
`Operad/PInfAss.lean`). Hence **the `Ass∞`-algebra structures on a dg super module `V` are the
`A∞`-structures in the bar convention, for the sign involution of the parity shift of `V`,
whose first operation is the differential** (`PInfAss.pinfEquiv`, `Operad/PInfAssEquiv.lean`).

**`Lie∞`-algebras are `L∞`-algebras.** For binary quadratic data over a field of characteristic
zero, `P^¡(Fin n)` is the top homology of the shuffle bar complex (`ShuffleBarSym.dualKDEquiv`,
`Operad/KoszulDualKD.lean`), so `Lie^¡` has dimension one in every arity `n ≥ 2`
(`LieDual.finrank_dual_lie`). The Koszul dual cooperad is functorial in the quadratic data
(`Koszul.dualMap`, `Operad/KoszulDualFunctor.lean`), and the commutator, which satisfies the Jacobi
identity (`LieDual.φL_jacobi`), embeds `Lie^¡` in the cooperad of signed linear orders
(`LieDual.toOrd`, `LieDual.toOrd_injective`, `Operad/LieDual.lean`), onto the line of the
alternating sum of the linear orders in every arity (`LieDual.toOrd_eq`, `LieDual.exists_nu`,
`Operad/LieAlt.lean`). For a cooperad of alternating lines (`AltGen`, `Operad/AltFamily.lean`),
which `Lie^¡` is (`LieDual.altGen`, `Operad/LieTwisting.lean`), the invariant families are the
alternating families of operations (`AltGen.inv_ext`, `AltGen.exists_lam`), and the convolution
product at a generator is the sum, over the nonempty subsets of the inputs, of the planar terms at
the initial windows, moved to the subset by a permutation with its sign (`AltGen.star_nu`). In the
endomorphism operad of a super module, relabelling by a permutation with its sign is, after the
décalage, the Koszul sign of the permutation for the shifted parities (`PInfLie.dec_sv_map`), an
operation alternates iff its décalage is graded symmetric (`PInfLie.dec_symm`,
`PInfLie.map_of_dec_symm`), and the Koszul sign of an unshuffle is `LInf.usgn` (`PInfLie.ks_unsh`),
so the convolution square at a generator is the generalized Jacobi expression (`PInfLie.dec_sv_sum`,
`Operad/PInfLie.lean`). Hence **the `Lie∞`-algebra structures on a dg super module `V` are the
`L∞`-structures in the bar convention (`LInf.IsLInf`), for the sign involution of the parity shift
of `V`, with no operation of arity zero, whose first operation is the differential**
(`PInfLie.pinfEquiv`, `Operad/PInfLieEquiv.lean`).

**`Com∞`-algebras are `C∞`-algebras.** The symmetrization of the generators carries the relations of
`Ass` into those of `Com` (`ComDual.jCom_rel`), so the signed linear orders map to `Com^¡`
(`ComDual.rho`, `Operad/ComDual.lean`), which has dimension `(n - 1)!` in every arity `n ≥ 2`
(`ComDual.finrank_dual_com`). The shuffles, the restrictions of the alternating sums to the sets of
orders given by constraints on the two sides of a splitting of the inputs, span a coideal
(`ComDual.shCoideal`), killed in `Com^¡` by the universal property of the cut cooperad
(`ComDual.rho_eq_zero`, `Operad/ComShuffle.lean`). Every order is a combination of shuffles and of
orders starting with the first input (`ComDual.single_mem_sup`), and these embed in `Com^¡`
(`ComDual.rho_injective_first`), so `ComDual.rho` is onto, with kernel the span of the standard
shuffle elements (`ComDual.rho_surjective`, `ComDual.rho_eq_zero_iff`, `Operad/ComKernel.lean`). The
twisting morphisms out of a quotient of a coaugmented cooperad are the twisting morphisms vanishing
on the kernel (`Twisting.equivOfSurjective`, `Operad/TwistingQuot.lean`), and an invariant family
vanishes on a standard shuffle element iff its operation in the bar convention vanishes on the
signed shuffles of homogeneous words (`PInfCom.shStd_eq_zero_iff`). Hence **the `Com∞`-algebra
structures on a dg super module `V` are the `C∞`-structures in the bar convention (`CInf.IsCInf`),
for the sign involution of the parity shift of `V`, whose first operation is the differential**
(`PInfCom.pinfEquiv`, `Operad/PInfCom.lean`).

**The graded endomorphism operad.** `Operad/GradedEnd.lean` builds, for a super module (a module
with parity projections, `SuperMod`), its **graded endomorphism operad** `EndGr R V`
(`EndGr.instGrOperad`): an operation with inputs `A` is a multilinear map `V^A → V` for every
order of `A`, the maps for two orders differing by the Koszul sign of the reordering (one sign for
each pair of odd inputs in opposite positions, a cocycle: `GrEnd.rsg_trans`). At a composite
order the composite is the Koszul composite (`GrEnd.kcomp`), the inner operation moving across the
inputs before the slot. The calculus restricts the inputs of a multilinear map to parities and
twists by signs depending on them; the Koszul composite is natural in the orders
(`GrEnd.kcomp_twist_left`, `GrEnd.kcomp_twist_right`), sequentially associative on the nose and
parallel associative up to the Koszul sign (`GrEnd.kcomp_assoc_seq`, `GrEnd.kcomp_assoc_par`). An
algebra over a graded operad is a morphism into it (`GrAlgebra`).

**The Gerstenhaber and BV operads.** `Operad/GerOperad.lean` presents `Ger` by an even product and
an odd bracket subject to commutativity, symmetry, associativity, the Leibniz rule and the Jacobi
identity, and `BV` by an even product and an odd operator `Δ` with `Δ² = 0` whose deviation is a
derivation (`GerOp`, `BVOp`). **Their algebras are the Gerstenhaber and the BV algebras**
(`Ger.algebraEquiv`, `BV.algebraEquiv`): the relators vanish in the graded endomorphism operad
exactly on these structures (`Ger.relOf_eq_zero_iff`, `BV.relOf_eq_zero_iff`), computed through
planar composition at the standard orders (`EndGr.sv_nsc`) and the Koszul signs of permutations
(`EndGr.sv_map_apply`). The usual bracket `[x, y] = σ|x| l(x, y)` of a Gerstenhaber algebra satisfies
graded antisymmetry, the Poisson rule and the graded Jacobi identity in the conventions of
`Operad/GerBV.lean` (`Ger.IsGer.brk_jacobi`).

**The dimensions of the Poisson operad.** `Operad/KirillovKostant.lean` builds the
Kirillov–Kostant Poisson bracket on polynomials in words, `{X u, X v} = X (u ++ v) - X (v ++ u)`
(`KK.wordPoisAlg`). `Operad/PoisModel.lean` evaluates the Poisson operad there and finds `n!`
linearly independent operations of arity `n` (`PoisDim.factorial_le_finrank`).
`Operad/PoisPBW.lean` proves the matching upper bound with a rewriting system on the shuffle
presentation: a path order on words counting brackets and products (`PoisDim.poisOrder`), eight
rules whose ideal lies in the Poisson ideal (`PoisDim.rules_le`), and normal monomials — left combs
of products of Lie trees — that are determined by their reading words, so there are at most `n!`
of them (`PoisDim.card_irr_le`). Normal monomials always span, without resolvability
(`FreeSet.finrank_le_card_irr`), so **`dim Pois(n) = n!`** (`PoisDim.finrank_pois_eq`).

**The dimensions of the Gerstenhaber operad.** `Operad/ExteriorBV.lean` puts the
Chevalley–Eilenberg operator on the exterior algebra of a Lie algebra, `Δ (m ∧ x) = -D_m x - m ∧ Δ x`
with `D_m` the derivation extending `ad m`, and proves it is a BV operator — `Δ² = 0`
(`ExtBV.Δ_Δ`) and of order two (`ExtBV.dv_mul_even`, `ExtBV.dv_mul_odd`) — in any characteristic,
so the exterior algebra is a Gerstenhaber algebra (`ExtBV.isGer`, `ExtBV.gerAlg`).
`Operad/GerModel.lean` evaluates `Ger` on the exterior algebra of noncommutative polynomials and
finds `n!` independent operations (`GerDim.factorial_le_finrank`). `Operad/GerPBW.lean` transports
the rewriting system of `Pois` to the planar basis of the free graded operad, up to units
(`GerDim.uv_ctx`, `GerDim.cert`), for the upper bound (`GerDim.finite_finrank_le`), so
**`dim Ger(n) = n!`** (`GerDim.finrank_ger_eq`).

**The dimensions of the BV operad.** The bracket of `BV` is the inner derivation `δ` of the product
by the operator, and `δ² = 0`; so the Jacobi identity is `-δ` of the order relation, giving a
morphism `Ger → BV` (`BVGer.gerToBV`, `Operad/BVGer.lean`). Every operation of `BV` is an
operation of `Ger` with the operator inserted at a subset of the inputs (`BVGer.mem_SB`), by the
induction principle of presented graded operads (`FreeGr.mem_of_presGen`, `Operad/GrSuboperad.lean`),
so `dim BV(n) ≤ 2ⁿ n!` (`BVGer.finite_finrank_le`, `Operad/BVDim.lean`). The lower bound evaluates
`BV` on the exterior algebra of noncommutative polynomials times Heisenberg markers, which record
where the operator acted (`Operad/BVModel.lean`), so **`dim BV(n) = 2ⁿ n!`**
(`BVGer.finrank_bv_eq`).

**The diamond lemma and Gröbner bases in any arity.** `Operad/Diamond.lean` proves **Bergman's
diamond lemma** for linear rewriting on a free module with a well-founded order: the irreducible
monomials span a complement of the rewriting ideal if and only if every ambiguity is resolvable
relative to the order (`Rewriting.resolvable_iff`), with the normal form deciding membership in
the ideal and the irreducible monomials a basis of the quotient (`Rewriting.Resolvable.basis`).
`Operad/DiamondCtx.lean` specializes it to rules applied inside contexts (`CtxOrder`, `Rules`):
the ideal is generated by the relations (`Rules.ideal_eq_span`), disjoint ambiguities are always
resolvable, resolvability passes along factorizations, and **the Buchberger criterion**
(`Rules.isCompl_of_crit`) reduces everything to the critical ambiguities. `Operad/ShuffleAny.lean`
introduces **shuffle trees with generators of any arity** (`STree`), with substitution,
positions, replacement and truncation, and `Operad/ShuffleAnyGroebner.lean` makes them a rewriting
setting: monomials on finite sets of leaves, contexts, admissible orders (`STree.AdmOrder`), and
**the classification of ambiguities** — two occurrences of leading monomials are at incomparable
positions, or one is inside an input of the other, or they overlap and the ambiguity factors
through the truncation to their union (`STree.classify`). So **the Buchberger criterion holds for
shuffle operads with generators of any arity** (`STree.isCompl_of_critical`,
`STree.basisOfCritical`): if the critical ambiguities, whose monomials are covered by two
overlapping leading monomials, are resolvable, the normal monomials are a basis of the presented
operad in every arity. `Operad/ShuffleAnyOrder.lean` constructs **the path-lexicographic order**
from the words of the leaves (`STree.pathLex`) and proves it admissible (`STree.pathLexOrder`).

**Bergman's diamond lemma for free algebras and the Poincaré–Birkhoff–Witt theorem.**
`Operad/DiamondWords.lean` is the same theory for words, compared degree-lexicographically, with
the contexts `w ↦ u ++ w ++ v`: ambiguities are disjoint or factor through the segment covered
by two overlapping leading words (`Words.classify`), so the critical ambiguities decide everything
(`Words.isCompl_of_critical`). `Operad/PBW.lean` applies it to the quadratic-linear presentation
of the universal enveloping algebra — the classical instance of inhomogeneous Koszul duality —
and proves **the Poincaré–Birkhoff–Witt theorem** for a Lie algebra with a basis over any
commutative ring: the products of the basis vectors along nondecreasing words are a basis of
`UniversalEnvelopingAlgebra R g` (`PBW.basis`, `PBW.basis_apply`). The critical ambiguities are the
words `k j i` with `i < j < k`, resolved by the Jacobi identity (`PBW.overlap_res`); the quotient of
the free module on words by the ideal of the rules is the enveloping algebra (`PBW.quotEquiv`),
through the action of the Lie algebra on the quotient by left multiplication. In particular the
canonical map `g → U g` is injective for every Lie algebra which is free as a module
(`UniversalEnvelopingAlgebra.ι_injective_of_free`). `Operad/LieAss.lean` uses it to put **`Lie`
inside `Ass`**. An operation of arity two acting on every algebra as an antisymmetric bracket with
the Jacobi identity defines a morphism out of `Lie` (`Lie.homOfBracket`), free algebras being
faithful; the commutator `x₀ x₁ - x₁ x₀` of the associative operad (`Ass.commutator`) gives **the
commutator morphism** `Lie → Ass` (`Lie.toAss`, `Lie.toSymAss`). Over a field in which `2` is
invertible **it is injective in every arity** (`Lie.toAss_injective`, `Lie.toSymAss_injective`): an
operation it kills acts by zero on the enveloping algebra of the free `Lie`-algebra on `n`
generators, in which that Lie algebra embeds, and an operation is read off its action on the
generators. **Its image is the suboperad generated by the commutator** (`Lie.range_toAss_le`), so
`Lie` is that suboperad (`Lie.isoCommutator`, by `SymOperadHom.isoRange`). The dimension
`(n - 1)!` of `Lie` in arity `n` is `Lie.finrank_eq` (`Operad/ShuffleAnyLie.lean`).

**`PreLie` as rooted trees.** `Operad/PreLieTrees.lean` proves that **an operation of the pre-Lie
operad with inputs `A` is a combination of labelled rooted trees with vertex set `A`**
(`PreLie.treeEquiv : PreLie R A ≃ₗ[R] (RTree A →₀ R)`), by its action on the trees with one
vertex in the grafting algebra (Chapoton and Livernet), and that **`dim PreLie(n) = nⁿ⁻¹`** over a
field (`PreLie.finrank_eq`). Labelled rooted trees are parent functions on finite sets of labels
(`RootedTree`, `Operad/RootedTree.lean`); the free module on them, with the sum of the graftings
of one tree at the vertices of another, is a right pre-Lie algebra (`RootedTree.graft_preLie`,
`Operad/GraftAlgebra.lean`). Injectivity uses the symmetric braces of a pre-Lie algebra
(`PreLieBrace.brace_comp_perm`, `Operad/PreLieBrace.lean`), through which trees take values in
any pre-Lie algebra multiplicatively (`PreLieBrace.treeVal_graft`, `Operad/PreLieTreeVal.lean`),
and the faithfulness of free algebras; surjectivity uses that an operad presented by binary
generators is generated by them (`BinPres.induction_on`). Cayley's formula, `nⁿ⁻¹` rooted trees
on `n` labelled vertices, comes from counting rooted forests with a given set of roots
(`Cayley.card_forests`, `Operad/Cayley.lean`). **In the basis of trees, the composition of the
pre-Lie operad is insertion at a vertex**: `Operad/PreLieInsertion.lean` proves that the trees of
`comp i p q` are the sums of the insertions of the trees of `q` at the vertex `i` of the trees of
`p`, over every way of attaching the children of `i` to vertices of the inserted tree
(`PreLie.treeAct_comp`, `PreLie.treeAct_comp_trees`), and that relabelling an operation relabels
its trees (`PreLie.treeAct_map`); insertion, relabelling and grafting several trees are in
`Operad/RootedTreeOps.lean`. The operad of rooted trees is not constructed as an operad in its own
right; its composition is the transported one.

**PBW implies Koszul in any arity.** `Operad/ShuffleAnyBar.lean` builds **the bar construction of
the free shuffle operad** on generators of any arity: bar trees are monomials whose vertices carry
a flag saying whether the edge above is cut; a vertex is named by the least leaf and the number of
vertices of its subtree, names which are distinct in a monomial (`STree.nodup_vkeys`); merging
along each cut edge with the sign of its position among the cuts is a differential squaring to
zero (`STree.Bar.d_d`). For homogeneous rules `G`, the **flagged rules** `G.bar` rewrite a leading
monomial at an uncut edge; their ideal is a subcomplex (`Rules.bar_d_mem_ideal`), and the quotient
is the bar construction of the operad presented by `G`. `Operad/ShuffleAnyBarNormal.lean` shows
that the critical ambiguities of the flagged rules have no cut edge (`Rules.critical_cuts`), so
they are flagged images of ambiguities of `G` and **resolvability passes to the bar
construction** (`Rules.bar_resolvable`): a PBW basis of the operad gives a basis of normal bar
trees. `Operad/ShuffleAnyKoszul.lean` shows that **normality is local** for quadratic rules — a
bar tree is normal exactly when the edges whose window is leading are cut
(`Rules.bar_normal_iff_quad`) — and proves **PBW implies Koszul**
(`Rules.isKoszul_of_resolvable`, and `Rules.isKoszul_of_critical` from the critical ambiguities):
the homology of the bar construction vanishes below the diagonal in every arity. The proof is
Hoffbeck's, through two abstract tools in `Operad/Hoffbeck.lean`: complexes of cuts, whose
differential restricted to the non-leading cuts is contracted by cutting along a non-leading edge
(`CutComplex.dL_hL_add`), and the filtration argument over a well-founded order, by induction in
the Dershowitz–Manna order on finite sets (`Hoffbeck.exact_of_leading`).

**The Koszul dual cooperad in any arity.** `Operad/ShuffleAnyKoszulDual.lean` defines **the
Koszul dual cooperad** of the shuffle operad presented by quadratic rules as the top homology of
its bar construction: the combinations of bar trees with every edge cut whose differential lies in
the ideal of the flagged rules (`Rules.KD`). For a quadratic Gröbner basis it has **a basis
indexed by the full monomials** (`Rules.kdBasis`), those every edge of which is leading: each full
monomial with every edge cut is the leading term of a cycle, equal to it up to trees over strictly
smaller monomials (`Rules.exists_kappa`), and these cycles are a basis, so **the dimension of the
Koszul dual cooperad is the number of full monomials** (`Rules.rank_KD`, `Rules.finrank_KD`) with
no finiteness assumption. The cycles come from the exactness of the bar construction over the
down-closed set of monomials below a full one (`Rules.bar_exact_down`, from
`Hoffbeck.exact_of_leading_down`); they are linearly independent and spanning by two lemmas on
triangular families (`Hoffbeck.linearIndependent_of_triangular`, `Hoffbeck.span_of_triangular`),
the leading monomial of a cycle being full since cutting along an edge which is not leading
contracts its leading part (`Rules.isFull_of_mem_KD`).

**The free shuffle operad on generators of any arity.** `Operad/ShuffleFreeAny.lean` makes the
shuffle monomials an instance of `ShuffleOperad` (`FreeSh`): on a finite linear order `A`, the
combinations of shuffle monomials whose leaves are the positions of the elements of `A`
(`opos`). Composition along a shuffle grafts the inner monomial at the leaf of the input, the
leaves relabelled by the positions of their images (`STree.graft`), and the shuffle condition
makes the graft a shuffle monomial (`STree.isShuffle_graft`, `STree.labels_graft`); the axioms
are those of substitution (`STree.subst_graftFam_seq`, `STree.subst_graftFam_par`). Grafting on
either side is a context of the Gröbner theory (`STree.isSCtx_graft_left`,
`STree.isSCtx_graft_right`), so **the ideal of rules is a shuffle operad ideal**
(`Rules.shuffleIdeal`), and the shuffle operad presented by a resolvable set of rules has **the
normal monomials as a basis** (`Rules.presentedBasis`). `Operad/ShuffleFreeUniv.lean` proves
**the universal property of the free shuffle operad** (`FreeSh.lift`, `FreeSh.lift_gen`,
`FreeSh.hom_ext`, `FreeSh.eq_lift`): a morphism of shuffle operads out of it is the same as
values of the generators. In an arbitrary shuffle operad, grafting along the identity of natural
numbers — inputs `T` at the input `min T` of inputs `S` — is a shuffle composition, with unit
laws, sequential and parallel associativity and equivariance (`compN_seq`, `compN_par`,
`map_relIso_compN`), order isomorphisms of finite linear orders being unique; trees are evaluated
by total composition one input at a time (`ev`), respecting grafting and relabelling
(`ev_subst`, `ev_relabel`); a graft along a shuffle is the canonical graft of relabelled
monomials, and the free shuffle operad is generated by its generators.
`Operad/ShufflePresUniv.lean` proves **the universal property of the presented shuffle operad**
(`Rules.presLift`, `Rules.presLift_gen`, `Rules.presented_hom_ext`, `Rules.holds_of_hom`,
`Rules.eq_presLift`): a morphism out of it is the same as values of the generators satisfying
the relations (`Rules.Holds`). Evaluation respects contexts (`ev_ctx`) — the inputs moved to
their least leaves, substituted one at a time, and the subtree grafted at its least leaf — so it
kills the ideal of the rules as soon as it kills the relations (`Rules.evL_ideal`); quotients of
shuffle operads have the universal property of quotients (`ShuffleOperadIdeal.liftHom`).
`Operad/ShuffleFreeSym.lean` proves that **the free symmetric operad is the free shuffle operad
on the relabelled generators**: for generators without operations of arity zero, the lift of the
generators with a permutation of their inputs, `T k × Perm (Fin k)`, is an isomorphism of shuffle
operads onto the underlying shuffle operad of `Lin R (FreeSet T)` (`FreeSet.fromSh`,
`FreeSet.toSh_comp_fromSh`, `FreeSet.fromSh_comp_toSh`), so the free symmetric operad has on every
finite linear order a basis of shuffle monomials (`FreeSet.shuffleBasis`). The inverse sorts:
labelled planar trees form a set operad receiving the free one (`LT`, `FreeSet.toLT`), and a
planar tree with distinct leaves becomes a shuffle tree once the children of every vertex are
sorted by their least leaves, the vertex recording the permutation (`PTree.sortTree`); sorting
commutes with strictly increasing relabellings and with substitutions increasing with the least
leaves (`PTree.sortTree_map`, `PTree.sortTree_bind`), so it is a morphism of shuffle operads
(`LT.sortHom`).
For rules on the positions `0, …, n - 1`, **the ideal of the rules is the shuffle ideal generated
by their relations** (`Rules.shuffleIdeal_eq_span`): the presented shuffle operad is presented by
generators and relations. `Operad/ShuffleSymPres.lean` transports presentations: **the underlying
shuffle operad of the symmetric operad presented by relators is the free shuffle operad on the
relabelled generators modulo the sorted relabellings of the relators** (`FreeSet.shuffleRel`,
`FreeSet.presToSh`, `FreeSet.presEquiv`), so that when these generate the ideal of a resolvable
set of rules, **the normal monomials are a basis of the symmetric operad** (`FreeSet.presBasis`,
Dotsenko–Khoroshkin).
`Operad/ShuffleFreeBin.lean` specializes this to binary generators: the binary shuffle trees
with decorations `G × Perm (Fin 2)` are the shuffle monomials (`LTree.monoEquiv`), a basis of
`FreeBin R G` (`FreeBin.shuffleBasis`), of dimension `(2n - 1)!! (2 |G|)ⁿ` in arity `n + 1`
(`FreeBin.finrank_eq_doubleFactorial`), and binary presented operads have PBW bases from
resolvable rules (`BinPres.presBasis`).

**Inhomogeneous presentations.** `Operad/ShuffleAnyInhom.lean` treats rules whose tails have at
most as many vertices as their leading monomials, such as quadratic-linear rules. Contexts shift
weights uniformly (`STree.IsSCtx.weight_add`), so every admissible order has a weight-graded
refinement (`STree.AdmOrder.byWeight`). The **leading part** `G.top` keeps the top-weight terms
of the tails; over a weight-graded order, **the leading part of a resolvable presentation is
resolvable** (`Rules.top_resolvable`), so the quadratic part of a quadratic-linear presentation
with a PBW basis is Koszul (`Rules.top_isKoszul`). **The PBW theorem** (`Rules.pbw`,
`Rules.grEquiv`): a combination of monomials of weight `n` is congruent to one of lower weight
modulo the relations exactly when it lies in the ideal of the leading part, that is, the
associated graded of the filtered operad presented by `G` is the operad presented by `G.top`.

**The Koszul dual dg cooperad of quadratic-linear data.** `Operad/KoszulInhom.lean` is in the
graded symmetric setting, over a field of characteristic zero. For `P = T(E)/(r)` with quadratic
part `qP = T(E)/(q)`, quadratic-linear data (`Koszul.IsQL`) ask that every element of `q` is
congruent to a generator modulo `(r)`, that the generators embed into `P`, and that the elements
with two vertices of `(r)` lie in `(q)`: the PBW property in weights one and two, which implies
the conditions `(ql₁)` and `(ql₂)` of Loday and Vallette. Then the Koszul dual cooperad `qP^¡`
has a differential `d_φ` (`Koszul.dQL`), an odd coderivation of square zero: **the Koszul dual
dg cooperad `(qP^¡, d_φ)`** (`Koszul.DualQL`), with `κ ∘ d_φ = -(κ ⋆ κ)` in `P`
(`Koszul.proj_kapL_dQL`), and `d_φ = 0` when `r = q` (`Koszul.dQL_eq_zero`). It is the bar
differential on the image of `qP^¡` in `B(P, I)`: the comparison morphism
`i : (qP^¡, d_φ) → B(P, I)` is an injective morphism of dg cooperads (`Koszul.toBarDG`,
`Koszul.toBarQ_dQL`). The proof that the bar differential preserves the image uses a retraction
of the suspended generators `sE → sI` (`GrSpeciesHom.exists_retraction`, in
`Operad/SpRetraction.lean`), the Maurer–Cartan equation `π ∘ d_B = -(π ⋆ π)` (`Bar.piL_d`) and
the uniqueness of morphisms into a cut cooperad (`Koszul.mapSp_mapSp_retr`,
`Koszul.imRetr_le`). The desuspension `κ : (qP^¡, d_φ) → P` is a twisting morphism
(`Koszul.twistingQL`), the morphism `Ω(qP^¡, d_φ) → P` is the counit of the bar–cobar
adjunction after `Ωi` (`Koszul.cobarMorQL`), and **it is a quasi-isomorphism iff `i` is one in
the arities at least two** (`Koszul.cobarMorQL_bijective_iff`).

**The resolution of an operad with quadratic-linear relations.** `Operad/KoszulInhomQIso.lean`
proves that, for quadratic-linear data whose quadratic part `qP` is Koszul and with the
Poincaré–Birkhoff–Witt property (`Koszul.IsPBW`: an element of `(r)` with at most `n` vertices
has its component with `n` vertices in `(q)`), **the morphism `Ω(qP^¡, d_φ) → P` is a
quasi-isomorphism** (`Koszul.cobarMorQL_bijective`), and so is the comparison morphism
`(qP^¡, d_φ) → B(P, I)` in the arities at least two (`Koszul.toBarDG_bijective`).
`Operad/KoszulInhomRes.lean` has the weights: the Koszul dual cooperad is stable under the vertex
count of `T^c(sE)` (`Koszul.vcount_mem_dual`), so `Ω(qP^¡, d_φ)` is spanned by its weight spaces
(`Koszul.iSup_wtQL`); the cobar differential preserves the weights (`Koszul.d_wtQL`) and the
part coming from `d_φ` lowers them by one (`Koszul.wtQL_deltaQL`). An exactness criterion by
weights (`exists_eq_D_of_graded`) then reduces the statement to two inputs: the PBW property
identifies the symbol of an element killed by `Ω(qP^¡, d_φ) → P`
(`Koszul.cobarMorQ_eq_zero_of_pbw`), and the Koszulness of `qP` gives exactness in each weight
(`Koszul.exists_d_eq_of_isKoszul`). The PBW property is a hypothesis: it is not derived from the
Koszulness of `qP` and the conditions on the relators, and the PBW theorem of
`ShuffleAnyInhom.lean`, in the shuffle setting, is not connected to it.

**L∞-algebras.** `Operad/LInfinity.lean` defines **L∞[1]-structures** on a super module (the
shifted convention): odd, graded symmetric operations of every arity with the generalized Jacobi
identities `∑_S ± ℓ(ℓ(v_S), v_{Sᶜ}) = 0` over the nonempty sets of inputs, with the Koszul signs
of the unshuffles (`LInf.IsLInf`). Those concentrated in arities one and two are exactly an odd
differential and an odd graded symmetric bracket with `d² = 0`, the Leibniz rule and the shifted
Jacobi identity (`LInf.isLInf_two_iff`), and **dg Lie algebras are L∞-algebras**: a dg Lie
superalgebra gives an L∞[1]-structure on its parity shift, with `ℓ₂(x, y) = [ε x, y]`
(`LInf.isLInf_of_dgLie`).
`Operad/CInfinity.lean` defines **C∞-structures**: A∞-structures whose operations vanish on the
signed shuffles of homogeneous words, the interleavings being weighted by the Koszul signs of the
unshuffles (`CInf.IsCInf`, `CInf.merge`); **a dg algebra is C∞ exactly when its product is
commutative in the bar convention**, `μ(x, y) + σ(|x| |y|) μ(y, x) = 0` (`CInf.isCInf_dga_iff`).

**The homotopy transfer theorem.** `Operad/HTT.lean` proves Kadeishvili's theorem in the form of
Kontsevich–Soibelman and Merkulov: for a dg algebra `(V, d, μ)` in the bar convention and a
retraction onto the image of an even idempotent `e` with an odd homotopy `h` (`h d + d h = e - 1`),
the operations `b'₁ = e d e`, `b'ₙ = e ∘ ∑ μ (f, f)` over planar binary trees with `e` on the leaves
and `h` on the internal edges form an **A∞-structure** (`HTT.isAInf_transfer`,
`HTT.isAInf_transfer_of_dga`). The trees themselves satisfy the ∞-morphism equation
`d ∘ f + μ (f, f) = f ⋆ b'` (`HTT.morphism_eq`). The proof is an induction on the arity through the
Leibniz rule, associativity and the insertion law for binary composites of families
(`HTT.comp_BIN`, `HTT.BIN_assoc`, `HTT.tstar_BIN`); the side conditions on `h` are not needed.

**The homotopy transfer theorem for dg Lie algebras.** `Operad/LInfHTT.lean` proves the L∞
version: over a ring in which `2` is invertible, for a super module with `ε² = 1`, an
L∞[1]-structure `(d, b)` concentrated in arities one and two (a dg Lie algebra after
`LInf.isLInf_of_dgLie`) and a retraction `(e, h)` with `h d + d h = e - 1`, the operations
`ℓ'₁ = e d e`, `ℓ'ₙ = e ∘ ½ ∑ ± b (i∞, i∞)` over the splittings of the inputs into two nonempty
parts, with the Koszul signs of the unshuffles, form an **L∞[1]-structure**
(`LInfT.isLInf_transfer`), and the trees `i∞₁ = e`, `i∞ₙ = h ∘ ½ ∑ ± b (i∞, i∞)` satisfy **the
∞-morphism equation** into `(d, b)` (`LInfT.morph_transfer`). The proof is Markl's induction of
`Operad/HTT.lean`, carried out on finite sets of inputs of any linear order, where a composite
with an inner operation puts its value as a new least input (`Operad/LInfTransfer.lean`); the
combinatorics are the splittings into three parts and a least-input argument for the Jacobi
identity, and the exchange of two adjacent inputs for graded symmetry (`Operad/LInfTree.lean`,
`Operad/UnshuffleSign.lean`). **∞-morphisms of L∞[1]-algebras** are formalized in
`Operad/LInfMorphism.lean`, in the coalgebra form with an odd parameter `θ`: series composed along
the partitions of the inputs with their Koszul signs (`Operad/LInfSeries.lean`, partitions as root
maps in `Operad/InputPartition.lean`), an L∞[1]-structure `ℓ` as `β_ℓ = (id, ℓ) : V ⇝ V ⊕ θV`, and
an ∞-morphism as an even series `F` with `F̂ ∘ β_ℓ = β_ℓ' ∘ F` (`LSer.IsInfMorph`). Composition of
series is associative (`LSer.comp_assoc`), the extension to `V ⊕ θV` takes composites to
composites (`LSer.hat_comp`), and so **∞-morphisms compose** (`LSer.IsInfMorph.comp`); the
identity is one (`LSer.isInfMorph_id`). For graded symmetric `F` the defining equation is
`∑_T ± F(ℓ(v_T), v_{Tᶜ}) = ℓ' ∘ F`, the convention of `LInf.IsLInf` (`LSer.hat_beta_snd`), and the
trees of the transfer form an ∞-morphism into the dg Lie algebra (`LSer.isInfMorph_transfer`).

**The homotopy transfer theorem for commutative dg algebras.** `Operad/CInfTransfer.lean` proves
that the transferred A∞-structure of `HTT.transfer` is a **C∞-structure** when the dg algebra is a
C∞-algebra, that is, when its product is commutative in the bar convention
(`CInfT.isCInf_transfer`). Families of operations are evaluated at finite sets of positions
(`CInfT.toSer`, `LSer.ev`), and a signed shuffle sum is a sum over the subsets of a set of
positions (`ShSplit.shf`, in `Operad/ShuffleSplit.lean`). The shuffle sum of a product cut at an
initial segment is a sum of products of the shuffle sums of the two sides (`ShSplit.shf_cut`), and
the product of two families at a set of positions is the sum over its cuts (`CInfT.ev_BIN`). By
induction on the arity, the trees vanish on shuffles (`CInfT.vanAt_tf`): of the cuts, only those
with all letters of one word on each side survive, and the two surviving terms cancel by
commutativity (`CInfT.shf_ev_BIN`, `CInfT.shf_BIN_self`).

**∞-morphisms of C∞-algebras.** `Operad/CInfMorphism.lean` defines them as ∞-morphisms of
A∞-algebras (`AInf.IsInfMorph`) whose components vanish on signed shuffles (`CInfM.IsCInfMorph`).
The identity is one, a strict morphism is one exactly when it is an ∞-morphism of A∞-algebras
(`CInfM.isCInfMorph_lin_iff`), and **∞-morphisms of C∞-algebras compose**
(`CInfM.IsCInfMorph.comp`): for an even inner series, composites of series vanishing on shuffles
vanish on shuffles (`CInfM.vanAt_comp`). The composite at a set of positions is a sum over the
compositions of its size (`CInfM.ev_comp`); for each composition, only the choices of blocks
holding letters of one word survive (`CInfM.shf_blocks`), and a composition with such a choice is
a pair of compositions of the two words with a shuffle of their blocks (`CInfM.fwd`,
`CInfM.bwd`). The trees of the transfer of a C∞ dg algebra vanish on shuffles
(`CInfM.shuffle_tf`).

## Roadmap

**The plan of record is now [`ROADMAP.md`](ROADMAP.md)** (2026-09-28), which settles the
symmetric spine as species-style partial composition and adds a set-operad layer. The items below
are kept as the history of how the library got here.

1. **The substitution product on species.** Two layers of it are in. The *unit* is
   `unitSpecies`, the free module on the bijections `S ≃ Fin 1`. The *indexing* is `Partition.lean`:
   partitions of a finite type transport along a bijection, functorially — `partMap_refl` and
   `partMap_trans` are the two laws the eventual `map` field will rest on.

   **Done since, by another route.** `Operad/Composite.lean` builds the product by generators
   `⟨m; y; e⟩` and relations, with no sum over partitions; `Operad/CompositeAssoc.lean` proves
   associativity, and `Operad/OperadMonoid.lean` proves that operads are its monoids. The plan at
   the time was the sum over partitions,
   `(F ∘ G)(S) = ⊕_π F(blocks π) ⊗ ⨂_{B ∈ π} G(B)`: decorate each partition with `F` of its block
   type and a `PiTensorProduct` of `G` over the blocks, sum over `Finpartition univ` (a
   `Fintype`), and prove the functor laws for that sum — the last being the hard part, since it
   means transporting a direct sum over a *transported* index.

   Worth weighing first: symmetric operads can instead be defined Markl-style, as our `NSOperad`
   plus `Σₙ`-actions and an equivariance axiom for partial composition. That is a much cheaper
   route to `Com`, `Lie` and `Pois`, which is what item 4 actually wants from this.
2. **`AssPres R ≅ Ass R`.** The comparison map exists now: `OperadIdeal.liftHom` is the
   universal property of the quotient, and combining it with `extendHom` gives
   `assPresToAss : NSOperadHom R (AssPres R) (Ass R)`. Proving it an isomorphism is the remaining
   half, and it is a genuine theorem rather than plumbing: it amounts to a normal-form result,
   that every planar tree is congruent modulo the associator to a fixed comb, so that
   `AssPres R n` is spanned by one element. Surjectivity is easy; injectivity is that argument.

   **Presentations are now packaged.** `Presentation.lean` turns "generators plus relations" into
   an operad and, more to the point, makes mapping *out* of one ask for exactly the mathematics:
   a `Rep` is a choice of image for each generator plus a proof that the relations die, and
   `lift` turns one into a morphism, with `lift_gen` and `hom_ext` as the two halves of the
   universal property. `assPresToAssOfRep_eq` checks the API against the map above.

2a. **The convolution algebra.** `Convolution.lean` defines `Conv R C P`, the degreewise linear
   maps from a cooperad to an operad, with the product that decomposes in `C`, applies the two
   maps, and recomposes in `P`. Bilinearity in both arguments is proved, as is the encoding check
   `convTerm_ass`, which computes a term in closed form for `C = P = Ass` — a mis-ordered
   composite would still typecheck but would fail that.

   **Done 2026-09-28:** `ConvolutionPreLie.lean` proves the pre-Lie identity and makes `ConvAlg`
   a Lie algebra; the paragraph below is the plan it followed. **What was missing was the pre-Lie
   identity for `⋆c`**, and it is a theorem of the size of
   `star_assoc_symm`, not plumbing. The route is the one `PreLie.lean` already walks: the
   associator splits into a nested part and a disjoint part, the nested part cancels by
   `decomp_assoc_seq` against `comp_assoc_seq`, and the disjoint part is symmetric in the last two
   arguments by `decomp_assoc_par` against `comp_assoc_par`. The one new difficulty is that the
   cooperad axioms are equalities of *linear maps* rather than of elements, so the bookkeeping
   cannot be done pointwise, and `swapLast` is what the parallel case will need. `Conv` is
   ungraded, so its Maurer–Cartan elements are not twisting morphisms; those live on the graded
   convolution operad `ConvOp` (`Operad/Twisting.lean`, `Operad/TwistingDG.lean`).
3. **The common operads.** `Ass`, `End`, `Mag`, `AssPres` and now **`Perm`** are in. `Lie` and
   `Pois` are *symmetric*, so they are blocked on item 1 rather than on effort. `Com` is **not** a
   gap: non-symmetrically it *is* `Ass`, since one generator per arity is one planar way to combine
   `n` ordered inputs, and the two separate only once `Σₙ`-actions exist.

   `Perm` is worth a note, because it is the exception to the library's design. Every other operad
   here keeps index data out of its types; `Perm`'s elements *are* indexed by the inputs, so its
   composition is a three-way case split on the index and its axioms are genuine `Fin`-sum
   bookkeeping. Three things make that tractable and are the shape to copy for any future operad
   of the same kind: `sum_split3` splits a sum over `Fin (a + n + b)` into the three ranges once,
   so no later proof mentions `Fin.castAdd`; the three value lemmas take the index bounds as
   explicit arguments rather than rebuilding them; and `sum_permComp` is proved *before* the
   associativity axioms, because both need it. It is also the statement that `evHom` is a
   morphism — in the game-theoretic reading, efficiency.

   One trap, recorded because it cost the most time: **`omega` does not know `Fin.isLt`**. Every
   arithmetic goal in `Perm.lean` is preceded by `have := i.isLt`, and every goal mentioning a
   `Fin.mk` is preceded by `simp only [val_mk']`; without those `omega` sees an unconstrained
   natural, or an atom, and fails.
4. **Derived operadic frameworks and their algebras.** Bar–cobar, Koszul duality, model
   structures, ∞-operads. The first prerequisite is now in: `Weight.lean` gives the weight
   grading — the number of internal vertices of a tree — with `Free.comp_mem_weightSpan` saying
   composition adds weights, and `assocRel_mem_weightSpan` showing the presentation of `Ass` is
   *quadratic*, which is exactly Koszul duality's hypothesis. Note the contrast with arity:
   composition changes arity in a way that depends on the slot, and weight not at all.

   **Cooperads now exist.** `NSCooperad` dualises the positional convention: infinitesimal
   decomposition `decomp a b n : C (a + n + b) →ₗ C (a + 1 + b) ⊗ C n` in place of `comp`, with
   each axiom the corresponding operad axiom reversed. Unlike the operad axioms these cannot be
   stated elementwise — a tensor product has no description by elements — so each is an equality
   of linear maps, and parallel coassociativity needs a braiding (`swapLast`) because the two
   orders of decomposing produce the same three pieces transposed. `instNSCooperadAss` is the
   first example. It is a weak check: on `R ⊗ R` every index-shuffled form of coassociativity
   holds, so a mis-stated axiom would not show up there.

   The bar and cobar constructions now exist (`Operad/Bar.lean`, `Operad/Cobar.lean`,
   `Operad/BarCobar.lean`). Model structures need limits and
   colimits in the category of operads, a separate and larger gap; ∞-operads need dendroidal
   machinery and are far off.

5. **A more thorough CI**, deliberately last. Today's workflow builds, greps for `sorry`, and
   runs the axiom audit. The additions worth making are mathlib's own linters, a scheduled build
   against Mathlib master to catch upstream drift early, `doc-gen4` output published to Pages,
   and a badge row.

### A note for anyone taking the mathlib route later

Mathlib turns out to have more relevant API than the closed PRs suggest.
`MultilinearMap.compMultilinearMap` is *already* total (May-style) operadic composition over
`Σ i, β i` with multilinearity proved; `curryMid`, `currySum`/`uncurrySum` and `domDomCongr`
handle slot extraction; `Fin.insertNth` comes with `update_insertNth`/`insertNth_update`. That
route was not taken here — building `comp` by hand keeps it definitionally transparent, which is
what makes four axiom proofs feasible — but it is the natural basis for a general-`V` version.
