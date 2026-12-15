/- Reading edition
P.M06401 · How far can a partial ring homomorphism be extended?

A homomorphism from a subring of K to Ω is determined by its graph, a subring of K × Ω. A
subring of K × Ω is such a graph when 0 is paired only with 0 (IsSingleValued, source line
9). Differences stay in the subring, so this condition makes the first projection injective
(lines 21–28). Lines 30–46 recover the domain and the homomorphism from the graph.

Extending the homomorphism means enlarging the graph. The condition passes to the union of
a chain, so Zorn's lemma gives a maximal graph M above any given one (lines 11–17).

Maximality is used through one test (lines 48–64). Let B be the domain of M and g : B → Ω
its homomorphism. For p in B[X] let pᵍ be p with g applied to the coefficients. Take y in K
and ω in Ω, and suppose that p(y) = 0 implies pᵍ(ω) = 0. Then the pairs (p(y), pᵍ(ω)) form a
single-valued graph that contains M and (y, ω). By maximality it equals M, so y is already
in B. IsMaximalPartialHom names this property. P.M82452 and P.M56700 use nothing else about
M.

For B = ℤ and g the reduction modulo 5, the pair y = 1/2, ω = 3 passes the test: every
integer polynomial with root 1/2 is a multiple of 2X − 1, and 2 · 3 = 1 modulo 5. For
y = 1/5 the polynomial 5X − 1 reduces to −1, so no ω passes.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.ValuationExtension
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def IsSingleValued (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem exists_maximal_single_valued_extension (Γ : Subring (K × Ω)) (hΓ : IsSingleValued Γ) :
    ∃ M, Γ ≤ M ∧ IsSingleValued M ∧ ∀ G, M ≤ G → IsSingleValued G → G = M := by
  obtain ⟨M, hMMem, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | IsSingleValued G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, hMMem, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def firstProjection (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem fst_injective_of_single_valued {M : Subring (K × Ω)} (hM : IsSingleValued M) : Function.Injective (firstProjection M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def graphDomain (M : Subring (K × Ω)) : Subring K := (firstProjection M).range

def graphEquivDomain {M : Subring (K × Ω)} (hM : IsSingleValued M) : M ≃+* graphDomain M :=
  RingEquiv.ofBijective (firstProjection M).rangeRestrict ⟨fun _ _ h => fst_injective_of_single_valued hM (congrArg Subtype.val h),
    (firstProjection M).rangeRestrict_surjective⟩

def graphHom {M : Subring (K × Ω)} (hM : IsSingleValued M) : graphDomain M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (graphEquivDomain hM).symm.toRingHom

theorem fst_mem_graph_domain {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ graphDomain M := ⟨⟨m, hm⟩, rfl⟩

theorem graph_hom_apply_fst {M : Subring (K × Ω)} (hM : IsSingleValued M) {m : K × Ω} (hm : m ∈ M) :
    graphHom hM ⟨m.1, fst_mem_graph_domain hm⟩ = m.2 := by
  have : (⟨m.1, fst_mem_graph_domain hm⟩ : graphDomain M) = graphEquivDomain hM ⟨m, hm⟩ := rfl
  simp only [graphHom, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def IsMaximalPartialHom (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem maximal_partial_hom_of_maximal_graph {M : Subring (K × Ω)} (hM : IsSingleValued M) (hmax : ∀ G, M ≤ G → IsSingleValued G → G = M) :
    IsMaximalPartialHom (graphDomain M) (graphHom hM) := fun y ω h => by
  let Φ : (graphDomain M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (graphDomain M).subtype y) (eval₂RingHom (graphHom hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, fst_mem_graph_domain hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, graph_hom_apply_fst hM hm]; rfl⟩
  have hf : IsSingleValued Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (graphDomain M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (graphHom hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact fst_mem_graph_domain hX

end ArithmeticCore.Pipeline.ValuationExtension
