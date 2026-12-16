/- Reading edition
P.M47490 · Why does (s - 1) * dedekindZeta M s form an entire Artin model for Gal(L/K) ⧸ Gal(L/M)?

In project-zeros, the main theorem dedekindZeta_entire_model (w262361, source lines 221–270, in
namespace ZetaTheory.ArtinHolomorphy3, w920300.w842245) takes a Galois extension of number fields
K, L : Type, an intermediate field M : IntermediateField K L, and a function Z : ℂ → ℂ with
hDataZ : Differentiable ℂ Z (w512847) and hZEq11 : ∀ s : ℂ, 1 < s.re →
Z s = (s - 1) * dedekindZeta M s (w146146). With ρ_M = Representation.ofMulAction ℂ (L ≃ₐ[K] L)
((L ≃ₐ[K] L) ⧸ M.fixingSubgroup), it proves
  isEntireArtinModel (representationTrace ρ_M) (Module.finrank ℂ ρ_M.invariants) Z
(w064071, w682963). Existence of Z is supplied by the caller, not asserted here.

Supporting lemmas live in ZetaTheory.ArtinHolomorphy3.InducedPermutationCharacters (w908679,
source lines 13–211):
- Fiber counting and induced class functions (lines 19–63). Unfolds inducedFunction2 (w376962,
  from P.M41277) in general (inducedClassFunction_apply, w101505, lines 19–21, rfl) and for the
  constant-1 function (inducedTrivial_apply, w695753, lines 23–26). Proves
  card_subtype_eq_sum_ite (w489184, lines 28–30), sum_comp_of_uniform_fibers (w169899,
  lines 32–41: ∑ a, F (q a) = |T| * ∑ x, F x when every fiber of q is equivalent to finite T),
  fiberEquivKer (w491834, lines 43–50: {a // π a = z} ≃ π.ker for surjective π : A →* G), and
  cosetFiberEquiv (w275127, lines 52–63: {y : G // (y : G ⧸ H) = c} ≃ H).
- Transitivity of induction (induced_trivial_transitivity, w075974, lines 65–123). For finite
  groups Γ, G : Type, subgroups B ≤ A ≤ Γ, H ≤ G, and surjective π : A →* G with
  ∀ a : A, (a : Γ) ∈ B ↔ π a ∈ H, shows inducedFunction2 A (inducedFunction2 H 1 ∘ π) g =
  inducedFunction2 B 1 g. Computes |B| = |π.ker| * |H| (hCardBEqKerMulH, w382820, lines 75–83;
  with nonzero cardinalities at lines 71–74, incl. hCardANeZero w671926, hCardNeZero w152520),
  rewrites inducedFunction2 H 1 (π a) as |B|⁻¹ * ∑_{y : A} 1_{y⁻¹ a y ∈ B} (hConjugateSumEq,
  w660186, lines 84–96), splits on x⁻¹ g x ∈ A (∉ A via B ≤ A, lines 97–110), reindexes x ↦ x * y
  via Equiv.mulRight (lines 111–113), then swaps the x, y sums and cancels |A| (lines 114–123).
- Traces and coset invariants (lines 125–179). trace_permutation_eq_fixed_points (w808509,
  lines 125–136; G need not be finite, only [Fintype X] [DecidableEq X]) equates the trace of
  ofMulAction ℂ G X g with its fixed-point count. trace_coset_rep_eq_induced (w570845,
  lines 138–150) equates the trace on G ⧸ H with inducedFunction2 H 1 via cosetFiberEquiv and
  g • yH = yH ↔ y⁻¹ g y ∈ H. finrank_coset_invariants_eq_one (w797479, lines 152–179) proves the
  invariant subspace equals ℂ ∙ v0 (hInvariantsEqSpan, w477261, lines 157–175), where v0 has
  coefficient 1 on every coset, and v0 ≠ 0 because the trivial coset (1 : G) : G ⧸ H exists.
- Galois restriction (section Restrict, lines 181–207). For number fields K, L, N : Type with
  [IsScalarTower K L N], [IsGalois K L], [IsGalois K N], defines fixingToGalRestrict L N :
  fixingSubgroup3 K N →* Gal(L/K) (w303353, w229611, lines 187–189) and proves surjectivity of
  toRelativeGalHom (w580628) (fixingToGal_surjective, w085443, lines 191–198, omitting
  [NumberField K] [IsGalois K N]) and of fixingToGalRestrict (fixingRestrict_surjective, w471397,
  lines 200–205, omitting [NumberField L]).

Proof of dedekindZeta_entire_model (source lines 226–270):
1. Rewrite finrank ρ_M.invariants to 1 (line 227), supply hDataZ for entireness (line 228), and
   fix s : ℂ with 1 < s.re.
2. Pick a common Galois overfield N of K and L that is Galois over ℚ and K via
   GaloisInduction.exists_galois_extension_over_rat_and_base (w070653, from P.M19830, line 229),
   giving IsScalarTower ℚ M N and IsGalois M N (lines 230–234).
3. Show fixingSubgroup3 M N ≤ fixingSubgroup3 K N (hBA, lines 235–242) and membership matches
   fixingToGalRestrict L N a ∈ M.fixingSubgroup (hB, lines 243–256, via restrictNormal_commutes
   and injectivity of algebraMap L N). Combining trace_coset_rep_eq_induced with
   induced_trivial_transitivity and fixingRestrict_surjective gives inducedRestrictedCharacter
   (w701386) N ρ_M = inducedFunction2 (fixingSubgroup3 M N) 1 (hchar, lines 257–265).
4. Rewrite Z s by hZEq11, apply logL_inflation_compat (w669657, from P.M05175) and hchar
   (line 266), then apply LocalFactors.series_induction_eq (w677200, from P.M62316) and
   LocalFactors.exp_artinLogSeries_trivial_eq_dedekindZeta (w298242, from P.M29016) (lines
   268–270).

Small cases. For M = ⊥ (M = K), M.fixingSubgroup = ⊤ and ρ_M is the 1-dimensional trivial
representation (trace 1, invariant dim 1). For M = ⊤ (M = L) with [L : K] = 2, M.fixingSubgroup
= ⊥ and ρ_M is the 2-dimensional regular representation (trace 2 at 1, 0 at the non-identity
element, matching inducedFunction2 ⊥ 1; invariant dim 1). In trace_permutation_eq_fixed_points,
X = Empty gives trace 0; G ⧸ H is always nonempty so its invariant dimension is 1, never 0.

Imported directly only by P.M94670 (outside all 56 entry trees).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.T.TrivialCharacterDedekindZeta
public import P.Zeta.I.InductionOfLocalFactorSeries
public import P.Zeta.A.ArtinInflationAndRiemannInputs
public import P.Zeta.C.CommonGaloisOverfieldOfNumberFields
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3.InducedPermutationCharacters

open scoped Classical

noncomputable section

theorem inducedClassFunction_apply {D : Type} [Group D] [Fintype D] (S : Subgroup D) (f : S → ℂ) (z : D) :
    inducedFunction2 S f z = (Nat.card S : ℂ)⁻¹ * ∑ x : D, if h : x⁻¹ * z * x ∈ S then f ⟨_, h⟩ else 0 :=
  rfl

theorem inducedTrivial_apply {D : Type} [Group D] [Fintype D] (S : Subgroup D) (z : D) :
    inducedFunction2 S (fun _ => 1) z = (Nat.card S : ℂ)⁻¹ * ∑ x : D, if x⁻¹ * z * x ∈ S then 1 else 0 := by
  rw [inducedClassFunction_apply]
  simp only [dite_eq_ite]

theorem card_subtype_eq_sum_ite {T : Type} [Fintype T] (p : T → Prop) :
    (Nat.card {t // p t} : ℂ) = ∑ t, if p t then 1 else 0 := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_comp_of_uniform_fibers {A X T : Type} [Fintype A] [Fintype X] [Finite T] (q : A → X)
    (e : ∀ x, {a // q a = x} ≃ T) (F : X → ℂ) :
    ∑ a, F (q a) = (Nat.card T : ℂ) * ∑ x, F x := by
  rw [← (Equiv.sigmaFiberEquiv q).sum_comp, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ a : {a // q a = x}, F (q ((Equiv.sigmaFiberEquiv q) ⟨x, a⟩))
        = ∑ _a : {a // q a = x}, F x := Finset.sum_congr rfl fun a _ => congrArg F a.2
    _ = (Nat.card T : ℂ) * F x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_congr (e x)]

def fiberEquivKer {A G : Type} [Group A] [Group G] (π : A →* G) (hπ : Function.Surjective π) (z : G) :
    {a // π a = z} ≃ π.ker :=
  (Equiv.subtypeEquivRight (q := fun a => π a = π (hπ z).choose) fun a => by
    rw [(hπ z).choose_spec]).trans
    { toFun := fun a => ⟨(hπ z).choose⁻¹ * a.1, by simp [MonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨(hπ z).choose * (k : A), by simp [(MonoidHom.mem_ker).1 k.2]⟩
      left_inv := fun a => by ext; simp
      right_inv := fun k => by ext; simp }

def cosetFiberEquiv {G : Type} [Group G] (H : Subgroup G) (c : G ⧸ H) :
    {y : G // (y : G ⧸ H) = c} ≃ H :=
  (Equiv.subtypeEquivRight
    (q := fun y : G => (y : G ⧸ H) = ((QuotientGroup.mk_surjective c).choose : G ⧸ H)) fun y => by
      rw [(QuotientGroup.mk_surjective c).choose_spec]).trans
    { toFun := fun y => ⟨(QuotientGroup.mk_surjective c).choose⁻¹ * y.1,
        QuotientGroup.eq.1 y.2.symm⟩
      invFun := fun h => ⟨(QuotientGroup.mk_surjective c).choose * (h : G), QuotientGroup.eq.2 (by
        rw [mul_inv_rev, inv_mul_cancel_right]
        exact H.inv_mem h.2)⟩
      left_inv := fun y => by ext; simp
      right_inv := fun h => by ext; simp }

theorem induced_trivial_transitivity {Γ G : Type} [Group Γ] [Fintype Γ] [Group G] [Fintype G]
    {A B : Subgroup Γ} (H : Subgroup G) (π : A →* G) (hπ : Function.Surjective π)
    (hBA : B ≤ A) (hB : ∀ a : A, (a : Γ) ∈ B ↔ π a ∈ H) (g : Γ) :
    inducedFunction2 A (fun a => inducedFunction2 H (fun _ => 1) (π a)) g = inducedFunction2 B (fun _ => 1) g := by
  have hK : ∀ F : G → ℂ, ∑ a : A, F (π a) = (Nat.card π.ker : ℂ) * ∑ z, F z :=
    fun F => sum_comp_of_uniform_fibers π (fiberEquivKer π hπ) F
  have hCardANeZero : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hB0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hK0 : (Nat.card π.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hCardNeZero : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hCardBEqKerMulH : (Nat.card B : ℂ) = Nat.card π.ker * Nat.card H := by
    let e : B ≃ {a : A // π a ∈ H} :=
      { toFun := fun b => ⟨⟨b, hBA b.2⟩, (hB _).1 b.2⟩
        invFun := fun a => ⟨a.1, (hB a.1).2 a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have cH : (Nat.card H : ℂ) = ∑ z : G, if z ∈ H then 1 else 0 := card_subtype_eq_sum_ite (· ∈ H)
    rw [Nat.card_congr e, card_subtype_eq_sum_ite, cH]
    exact hK (fun z => if z ∈ H then 1 else 0)
  have hConjugateSumEq : ∀ a : A, inducedFunction2 H (fun _ => 1) (π a) =
      (Nat.card B : ℂ)⁻¹ * ∑ y : A, if (y : Γ)⁻¹ * a * y ∈ B then 1 else 0 := by
    intro a
    have h1 : ∑ y : A, (if (π y)⁻¹ * π a * π y ∈ H then (1 : ℂ) else 0) =
        (Nat.card π.ker : ℂ) * ∑ z, if z⁻¹ * π a * z ∈ H then 1 else 0 :=
      hK (fun z => if z⁻¹ * π a * z ∈ H then 1 else 0)
    have h2 : ∀ y : A, ((y : Γ)⁻¹ * a * y ∈ B) ↔ (π y)⁻¹ * π a * π y ∈ H := by
      intro y
      have := hB (y⁻¹ * a * y)
      simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] using this
    simp only [h2]
    rw [h1, inducedTrivial_apply, hCardBEqKerMulH]
    field_simp
  have hx : ∀ x : Γ, (if h : x⁻¹ * g * x ∈ A then inducedFunction2 H (fun _ => 1) (π ⟨_, h⟩) else 0) =
      (Nat.card B : ℂ)⁻¹ * ∑ y : A, if (x * y)⁻¹ * g * (x * y) ∈ B then 1 else 0 := by
    intro x
    split_ifs with h
    · rw [hConjugateSumEq]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have e : (x * y)⁻¹ * g * (x * y) = (y : Γ)⁻¹ * (x⁻¹ * g * x) * y := by group
      rw [e]
    · symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 fun hy => absurd ?_ h)
      have e : x⁻¹ * g * x = (y : Γ) * ((x * y)⁻¹ * g * (x * y)) * (y : Γ)⁻¹ := by group
      rw [e]
      exact A.mul_mem (A.mul_mem y.2 (hBA hy)) (A.inv_mem y.2)
  have hy : ∀ y : A, ∑ x : Γ, (if (x * y)⁻¹ * g * (x * y) ∈ B then (1 : ℂ) else 0) =
      ∑ x : Γ, if x⁻¹ * g * x ∈ B then 1 else 0 :=
    fun y => Equiv.sum_comp (Equiv.mulRight (y : Γ)) (fun x => if x⁻¹ * g * x ∈ B then (1 : ℂ) else 0)
  rw [inducedClassFunction_apply A, inducedTrivial_apply B]
  calc (Nat.card A : ℂ)⁻¹ *
        ∑ x : Γ, (if h : x⁻¹ * g * x ∈ A then inducedFunction2 H (fun _ => 1) (π ⟨_, h⟩) else 0)
      = (Nat.card A : ℂ)⁻¹ * ((Nat.card B : ℂ)⁻¹ *
          ∑ y : A, ∑ x : Γ, if (x * y)⁻¹ * g * (x * y) ∈ B then 1 else 0) := by
        rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, Finset.sum_comm]
    _ = (Nat.card B : ℂ)⁻¹ * ∑ x : Γ, if x⁻¹ * g * x ∈ B then 1 else 0 := by
        rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card]
        field_simp

theorem trace_permutation_eq_fixed_points {G X : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    (g : G) : LinearMap.trace ℂ (MonoidAlgebra ℂ X) (Representation.ofMulAction ℂ G X g) =
      ∑ x : X, if g • x = x then 1 else 0 := by
  have h : Representation.ofMulAction ℂ G X g =
      (MonoidAlgebra.coeffLinearEquiv ℂ : MonoidAlgebra ℂ X ≃ₗ[ℂ] (X →₀ ℂ)).symm.conj
        (Finsupp.lmapDomain ℂ ℂ (g • ·)) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm]
    rfl
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℂ Finsupp.basisSingleOne,
    Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [LinearMap.toMatrix_apply, Finsupp.single_apply]

theorem trace_coset_rep_eq_induced {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    LinearMap.trace ℂ _ (Representation.ofMulAction ℂ G (G ⧸ H) g) = inducedFunction2 H (fun _ => 1) g := by
  have hCardNeZero : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key : ∀ y : G, (g • (y : G ⧸ H) = y) ↔ y⁻¹ * g * y ∈ H := by
    intro y
    rw [show g • (y : G ⧸ H) = ((g * y : G) : G ⧸ H) from rfl, QuotientGroup.eq, ← H.inv_mem_iff]
    have e : ((g * y)⁻¹ * y)⁻¹ = y⁻¹ * g * y := by group
    rw [e]
  have h1 : ∑ y : G, (if g • (y : G ⧸ H) = y then (1 : ℂ) else 0) =
      (Nat.card H : ℂ) * ∑ c : G ⧸ H, if g • c = c then 1 else 0 :=
    sum_comp_of_uniform_fibers (fun y : G => (y : G ⧸ H)) (cosetFiberEquiv H) (fun c => if g • c = c then 1 else 0)
  simp only [key] at h1
  rw [trace_permutation_eq_fixed_points, inducedTrivial_apply, h1, inv_mul_cancel_left₀ hCardNeZero]

theorem finrank_coset_invariants_eq_one {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    Module.finrank ℂ (Representation.ofMulAction ℂ G (G ⧸ H)).invariants = 1 := by
  obtain ⟨v0, hc⟩ : ∃ v0 : MonoidAlgebra ℂ (G ⧸ H), ∀ c, v0.coeff c = 1 :=
    ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun _ => 1), fun c => by
      simp⟩
  have hInvariantsEqSpan : (Representation.ofMulAction ℂ G (G ⧸ H)).invariants = ℂ ∙ v0 := by
    ext f
    rw [Representation.mem_invariants, Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨f.coeff ((1 : G) : G ⧸ H), MonoidAlgebra.coeff_injective ?_⟩
      ext c
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
      have h := congrArg (fun v => MonoidAlgebra.coeff v ((1 : G) : G ⧸ H)) (hf y⁻¹)
      have e : y • ((1 : G) : G ⧸ H) = (y : G ⧸ H) := by
        rw [show y • ((1 : G) : G ⧸ H) = ((y * 1 : G) : G ⧸ H) from rfl, mul_one]
      simp only [Representation.coeff_ofMulAction, inv_inv, e] at h
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hc, smul_eq_mul, mul_one, ← h]
    · rintro ⟨a, rfl⟩ g
      rw [map_smul]
      congr 1
      apply MonoidAlgebra.coeff_injective
      ext c
      rw [Representation.coeff_ofMulAction, hc, hc]
  rw [hInvariantsEqSpan]
  refine finrank_span_singleton fun h => ?_
  have := hc ((1 : G) : G ⧸ H)
  simp [h] at this

section Restrict

variable {K L N : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field N]
  [NumberField N] [Algebra K L] [Algebra K N] [Algebra L N] [IsScalarTower K L N] [IsGalois K L]
  [IsGalois K N]

variable (L N) in
def fixingToGalRestrict : fixingSubgroup3 K N →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp toRelativeGalHom

omit [NumberField K] [IsGalois K N] in
theorem fixingToGal_surjective : Function.Surjective (toRelativeGalHom (K := K) (L := N)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ N) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

omit [NumberField L] in
theorem fixingRestrict_surjective : Function.Surjective (fixingToGalRestrict (K := K) L N) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) N g
  obtain ⟨h, rfl⟩ := fixingToGal_surjective (K := K) (N := N) σ
  exact ⟨h, rfl⟩

end Restrict

end

end ZetaTheory.ArtinHolomorphy3.InducedPermutationCharacters

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem dedekindZeta_entire_model [IsGalois K L] (M : IntermediateField K L) (Z : ℂ → ℂ)
    (hDataZ : Differentiable ℂ Z) (hZEq11 : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta M s) :
    isEntireArtinModel (representationTrace (Representation.ofMulAction ℂ (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)))
      (Module.finrank ℂ (Representation.ofMulAction ℂ (L ≃ₐ[K] L)
        ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)).invariants) Z := by
  classical
  rw [InducedPermutationCharacters.finrank_coset_invariants_eq_one]
  refine ⟨hDataZ, fun s hs => ?_⟩
  obtain ⟨N, _, _, _, _, _, _, _⟩ := GaloisInduction.exists_galois_extension_over_rat_and_base K L
  haveI : IsScalarTower ℚ M N := by
    first
    | infer_instance
    | exact IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : IsGalois M N := IsGalois.tower_top_of_isGalois ℚ M N
  have hBA : fixingSubgroup3 M N ≤ fixingSubgroup3 K N := by
    intro σ hσ
    show ∀ k : K, σ (algebraMap K N k) = algebraMap K N k
    intro k
    have h : σ (algebraMap M N ⟨algebraMap K L k, M.algebraMap_mem k⟩) =
        algebraMap M N ⟨algebraMap K L k, M.algebraMap_mem k⟩ := hσ _
    rw [IsScalarTower.algebraMap_apply K L N]
    exact h
  have hB : ∀ a : fixingSubgroup3 K N, (a : Gal(N/ℚ)) ∈ fixingSubgroup3 M N ↔
      InducedPermutationCharacters.fixingToGalRestrict L N a ∈ M.fixingSubgroup := by
    intro a
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      apply (algebraMap L N).injective
      have h' : (a : Gal(N/ℚ)) (algebraMap M N ⟨x, hx⟩) = algebraMap M N ⟨x, hx⟩ := h _
      exact (AlgEquiv.restrictNormal_commutes (toRelativeGal a) L x).trans h'
    · intro h
      show ∀ x : M, (a : Gal(N/ℚ)) (algebraMap M N x) = algebraMap M N x
      intro x
      have := congrArg (algebraMap L N) (h x x.2)
      exact (AlgEquiv.restrictNormal_commutes (toRelativeGal a) L x).symm.trans this
  have hchar : inducedRestrictedCharacter N (Representation.ofMulAction ℂ (L ≃ₐ[K] L)
      ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)) = inducedFunction2 (fixingSubgroup3 M N) (fun _ => 1) := by
    funext g
    unfold inducedRestrictedCharacter
    refine Eq.trans ?_ (InducedPermutationCharacters.induced_trivial_transitivity M.fixingSubgroup
      (InducedPermutationCharacters.fixingToGalRestrict L N) InducedPermutationCharacters.fixingRestrict_surjective hBA hB g)
    congr 1
    funext a
    exact InducedPermutationCharacters.trace_coset_rep_eq_induced _ _
  rw [hZEq11 s hs, logL_inflation_compat (M := N) _ hs, hchar, pow_one, mul_comm (s - 1)]
  congr 1
  rw [← LocalFactors.exp_artinLogSeries_trivial_eq_dedekindZeta (K := M) (L := N) hs,
    ← LocalFactors.series_induction_eq (M := N) (K := M) (fun _ => (1 : ℂ)) hs]
  rfl

end

end ZetaTheory.ArtinHolomorphy3
