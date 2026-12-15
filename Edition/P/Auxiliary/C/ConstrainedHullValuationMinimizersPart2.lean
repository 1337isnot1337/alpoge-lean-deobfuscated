/- Reading edition
Defines the least graded-valuation value over admissible extensions bounded by compact
convex bodies in the label hull, and proves minimizers exist, monotonicity, ultralimit
closure, interpolation estimates and finite hull approximation.
-/

module

public import P.Auxiliary.G.GradedValuationBasicApiPart2
import P.Auxiliary.C.ConvexLimitsAndContractionPart2
import P.Auxiliary.S.SupportIntegralPositionBoundsPart2
import P.Auxiliary.Z.ZeroOneContractionPowerReductionPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def labelHull (y : V → EuclideanPlane) : Set EuclideanPlane := convexHull ℝ (Set.range y)

def labelInHull (y : V → EuclideanPlane) (v : V) : labelHull y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsConvexBodyFamily (R : Set EuclideanPlane) (K : B → Set EuclideanPlane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def IsAdmissibleExtension (F : Flat) {R : Set EuclideanPlane} {G : ℝ} (K : B → Set EuclideanPlane) (ψ : GradedValuation R B G) : Prop :=
  ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) →
      ψ.I b pos ≤ halfSupportIntegral2 (K b)

def constrainedValue (F : Flat) (T : StructuralData B Z W V X) (y : V → EuclideanPlane) (K : B → Set EuclideanPlane) : ℝ :=
  sInf {r | ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ ∧ r = ψ.val T (labelInHull y)}

variable (F : Flat) {T : StructuralData B Z W V X} {y : V → EuclideanPlane}

theorem admissible_of_fiber_hull_bounds {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {ψ : GradedValuation R B G}
    (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ halfSupportIntegral2 (nodePositions node (Subtype.val ∘ pos) b)) :
    IsAdmissibleExtension F (fun b => convexHull ℝ (nodePositions node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (nodePositions node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := TensorPowers.I_le_width_add_excess hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      nodePositions node (Subtype.val ∘ pos) b := by
    rw [nodePositions, Set.image_eq_range]; rfl
  rw [e, halfPerimeter_convexHull hfin.isBounded] at h1
  rw [halfPerimeter_convexHull hfin.isBounded]
  linarith [hI b]

theorem IsAdmissibleExtension.evaluation_bound {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K : B → Set EuclideanPlane} {ψ : GradedValuation R B G}
    (h : IsAdmissibleExtension F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlane) ∈ K (node a)) :
    HasLabelCostBound F.toTensorValuation T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => halfSupportIntegral2 (K b) := by
  intro M _ choices u θ hNonzero
  have e := h.1 ((T.attachLabels node choices).weightedContraction u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.height_le_pow_mul_sum _ _ u θ).trans ?_
  rw [ψ.val_attach_eq_add_sum hG h0 y node pos choices fun b => TensorPowers.nonempty_of_branch_restrict_ne_zero hNonzero b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem IsAdmissibleExtension.mono {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K K' : B → Set EuclideanPlane} {ψ : GradedValuation R B G}
    (h : IsAdmissibleExtension F K ψ) (hK : IsConvexBodyFamily R K) (hK' : IsConvexBodyFamily R K') (hSubset32 : ∀ b, K b ⊆ K' b) :
    IsAdmissibleExtension F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, hNonempty11, hSK, hS⟩ := exists_finite_approx2 (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := hNonempty11.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := TensorPowers.I_le_width_add_excess hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => hSubset32 b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set EuclideanPlane) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem exists_admissible_of_ultralimit {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → GradedValuation R B G) (hΨ : ∀ i, (Ψ i).ExtendsTensorValuation F.toTensorValuation Subtype.val id) {K : B → Set EuclideanPlane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : EuclideanPlane) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ halfSupportIntegral2 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : GradedValuation R B G, IsAdmissibleExtension F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := GradedValuation.exists_ultralimit2 hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem eventually_inv_succ_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem constrained_value_le_val {K : B → Set EuclideanPlane} {ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y)} (h : IsAdmissibleExtension F K ψ) :
    constrainedValue F T y K ≤ ψ.val T (labelInHull y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.nonneg2 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem is_convex_body_family_const_hull [Nonempty V] : IsConvexBodyFamily (labelHull y) fun _ : B => labelHull y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_half_support_pos (hy : 0 < Flat.halfSupportIntegral y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, halfSupport_const] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem g_le_half_support_of_mem_hull (pos : A → labelHull y) : F.g (Subtype.val ∘ pos) ≤ Flat.halfSupportIntegral y := by
  rw [TensorPowers.g_eq_halfSupport, halfSupport_eq_halfPerimeter, ← halfPerimeter_convexHull (Set.finite_range y).isBounded]
  exact halfPerimeter_mono (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
include h0 hy

private theorem exists_extension_of_pow_bounds (node : A → B) (pos : A → labelHull y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, HasLabelCostBound F.toTensorValuation (T.scale2 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
      ψ.val T (labelInHull y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := nonempty_of_half_support_pos hy
  exact exists_functional_of_pow_bound F.toTensorValuation Subtype.val hy (by intro V' _ _ p; exact g_le_half_support_of_mem_hull F p) h0
    (labelInHull y) node pos s r h

private theorem exists_admissible_extension {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → labelHull y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := TensorPowers.exists_tensorPow_placementBound F.toTensorValuation T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_extension_of_pow_bounds F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [TensorPowers.I_le_width_add_excess hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    halfPerimeter_nonneg (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem exists_constrained_minimizer {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ ∧ ψ.val T (labelInHull y) = constrainedValue F T y K := by
  obtain ⟨extension8, hAdmissible40⟩ := exists_admissible_extension F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), IsAdmissibleExtension F K ψ ∧ r = ψ.val T (labelInHull y)})
    ⟨_, extension8, hAdmissible40, rfl⟩
    (lt_add_of_pos_right (constrainedValue F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := exists_admissible_of_ultralimit F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (labelInHull y) (s := constrainedValue F T y K) fun ε hε =>
      (eventually_inv_succ_le hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (constrained_value_le_val F hψ)⟩

theorem constrained_value_antitone {K K' : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) (hK' : IsConvexBodyFamily (labelHull y) K')
    (h : ∀ b, K b ⊆ K' b) : constrainedValue F T y K' ≤ constrainedValue F T y K := by
  obtain ⟨ψ, hψ, e⟩ := exists_constrained_minimizer F h0 hy hK
  exact (constrained_value_le_val F (hψ.mono F hy hK hK' h)).trans_eq e

theorem exists_binary_eval_near_hull_value {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.scale2 ν).weightedContraction u θ ≠ 0 ∧
    ν * (constrainedValue F T y (fun _ => labelHull y) - ε) ≤ F.val (mkLabeled ((T.scale2 ν).weightedContraction u θ) y) := by
  have := nonempty_of_half_support_pos hy
  by_contra hNonzero
  push_neg at hNonzero
  have hFstFiberEq : ∀ b, nodePositions Prod.fst (Subtype.val ∘ fun p : B × V => labelInHull y p.2) b =
      Set.range y := by
    intro b; ext q; simp [nodePositions, labelInHull]
  obtain ⟨ψ, hψ, hValEq14, hI⟩ := exists_extension_of_pow_bounds F h0 hy Prod.fst (fun p : B × V => labelInHull y p.2)
    (r := fun _ => Flat.halfSupportIntegral y) fun n => TensorPowers.placementBound_of_val_le F.toTensorValuation y _ _
      (by
        rw [TensorPowers.g_eq_halfSupport, halfSupport_eq_halfPerimeter]
        refine halfPerimeter_mono ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (TensorPowers.tensorPow_val_le_of_bound F.toTensorValuation y (fun ν hν u θ hθ hc => (hNonzero ν hν u θ hθ hc).le) n)
  have hadm := admissible_of_fiber_hull_bounds F hy hψ Prod.fst_surjective (fun p : B × V => labelInHull y p.2)
    fun b => (hI b).trans_eq (by rw [hFstFiberEq, halfSupport_eq_halfPerimeter])
  simp only [hFstFiberEq] at hadm
  linarith [(constrained_value_le_val F hadm : constrainedValue F T y (fun _ => labelHull y) ≤ _)]

private theorem exists_family_of_approx_bounds {L : B → Set EuclideanPlane} (hL : IsConvexBodyFamily (labelHull y) L)
    (approxSet : ℕ → B → Set EuclideanPlane) (hKs : ∀ i, IsConvexBodyFamily (labelHull y) (approxSet i)) (hsub : ∀ i b, approxSet i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, constrainedValue F T y (approxSet i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, halfSupportIntegral2 (approxSet i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsConvexBodyFamily (labelHull y) K ∧ (∀ b, K b ⊆ L b) ∧ constrainedValue F T y K ≤ s ∧ ∑ b, halfSupportIntegral2 (K b) ≤ m := by
  choose K hK hExistsWitness2 using fun b => TensorPowers.exists_ultralimit_convex (hyperfilter ℕ) (hL b).2.1
    (fun i => approxSet i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have hEventuallyAllBounds := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => hExistsWitness2 b δ hδ
  choose psiAux hψs hSumCoord using fun i => exists_constrained_minimizer F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := exists_admissible_of_ultralimit F hy (hyperfilter ℕ) psiAux (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, hDeltaPos11, hDeltaMulLtEps⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [hEventuallyAllBounds δ hDeltaPos11] with i hi
      choose q hq hqAux using fun a => (hi b).1 _ (hp a)
      let q' : A → labelHull y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := TensorPowers.I_le_add_card_mul_dist hy (hψs i).1 b pos q' hqAux
      have h2 := (hψs i).2 b A q' hq
      linarith [halfPerimeter_le_of_near (hK b).2.1.isBounded hDeltaPos11.le (hi b).2])
    (labelInHull y) (s := s) fun ε hε => (eventually_inv_succ_le hε).mono fun i hi => by
      rw [hSumCoord i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (constrained_value_le_val F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, hDeltaPos11, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((eventually_inv_succ_le hDeltaPos11).and (hEventuallyAllBounds δ hDeltaPos11)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    halfPerimeter_le_of_near (hKs i b).2.1.isBounded hDeltaPos11.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem exists_minimal_total_support : ∃ K : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K ∧
    constrainedValue F T y K ≤ constrainedValue F T y (fun _ => labelHull y) ∧ ∀ K' : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K' →
      constrainedValue F T y K' ≤ constrainedValue F T y (fun _ => labelHull y) → ∑ b, halfSupportIntegral2 (K b) ≤ ∑ b, halfSupportIntegral2 (K' b) := by
  have := nonempty_of_half_support_pos hy
  let S := {t | ∃ K' : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K' ∧
    constrainedValue F T y K' ≤ constrainedValue F T y (fun _ => labelHull y) ∧ t = ∑ b, halfSupportIntegral2 (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => halfPerimeter_nonneg (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, is_convex_body_family_const_hull, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose approxSet hKs hΦ he using ht
  obtain ⟨K, hK, -, hFieldAux2, hApproxBound⟩ := exists_family_of_approx_bounds F h0 hy is_convex_body_family_const_hull approxSet hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, hFieldAux2, fun K' hK' hKPrimeAdmissible => hApproxBound.trans (csInf_le hbdd ⟨K', hK', hKPrimeAdmissible, rfl⟩)⟩

theorem exists_optimal_family_with_gap : ∃ K : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K ∧
    constrainedValue F T y K = constrainedValue F T y (fun _ => labelHull y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlane,
      IsConvexBodyFamily (labelHull y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (K' b)) →
      constrainedValue F T y K + θ ≤ constrainedValue F T y K' := by
  have := nonempty_of_half_support_pos hy
  obtain ⟨K, hK, hFieldAux2, hKMinimal⟩ := exists_minimal_total_support F h0 hy
  refine ⟨K, hK, le_antisymm hFieldAux2 (constrained_value_antitone F h0 hy hK is_convex_body_family_const_hull fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose approxSet hKs hsub hGap5 hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', hKCompat, -, hKApproxBound, hMLtZ⟩ := exists_family_of_approx_bounds F h0 hy hK approxSet hKs hsub
    (m := ∑ b, halfSupportIntegral2 (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := hGap5 i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hKMinimal K'' hKCompat (hKApproxBound.trans hFieldAux2)]

private theorem exists_approx_interpolated_extension {K P : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) {c : B → EuclideanPlane}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasLabelCostBound F.toTensorValuation (T.scale2 n) y node (c ∘ node) (n * C) 0) (hTauNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, TensorPowers.contractToward (c b) τ '' K b ⊆ P b) :
    ∃ ψ : GradedValuation (labelHull y) B (Flat.halfSupportIntegral y), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
      ψ.val T (labelInHull y) ≤ (1 - τ) * constrainedValue F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → labelHull y),
        (∀ a, (pos a : EuclideanPlane) ∈ P b) → ψ.I b pos ≤ halfSupportIntegral2 (P b) + η := by
  classical
  obtain ⟨extension8, hAdmissible40, e₀⟩ := exists_constrained_minimizer F h0 hy hK
  choose S hNonempty11 hSK hSAux3 using fun b => exists_finite_approx2 (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : EuclideanPlane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ labelHull y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → labelHull y := fun a => ⟨TensorPowers.contractToward (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) hTauNonneg (by ring)⟩
  obtain ⟨ψ, hψ, hValEq14, hI⟩ := exists_extension_of_pow_bounds F h0 hy Sigma.fst p
    (s := (1 - τ) * constrainedValue F T y K + τ * C) (r := fun b => (1 - τ) * halfSupportIntegral2 (K b)) fun n => by
      intro M _ choices u θ hNonzero
      have h3 := TensorPowers.placementBound_convex_comb (hAdmissible40.evaluation_bound F hy (TensorPowers.tensorPow_ne_zero h0 n)
        (labelInHull y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) hTauNonneg hτ1
        M choices u θ hNonzero
      simp only [extension8.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, hValEq14, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := hNonempty11 b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := TensorPowers.I_le_width_add_excess hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := halfPerimeter_mono (K := TensorPowers.contractToward (c b) τ '' (S b : Set EuclideanPlane)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [TensorPowers.width_image_contractToward (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (hNonempty11 b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (hSAux3 b) (sub_nonneg.2 hτ1), hI b, mul_nonneg hTauNonneg hη.le]

private theorem constrained_value_interpolation_le {K P : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) {c : B → EuclideanPlane}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasLabelCostBound F.toTensorValuation (T.scale2 n) y node (c ∘ node) (n * C) 0) (hTauNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, TensorPowers.contractToward (c b) τ '' K b ⊆ P b) :
    constrainedValue F T y P ≤ (1 - τ) * constrainedValue F T y K + τ * C := by
  choose Ψ hΨ hValEq14 hI using fun i : ℕ => exists_approx_interpolated_extension F h0 hy hK hc hC hTauNonneg hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := exists_admissible_of_ultralimit F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (eventually_inv_succ_le hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (labelInHull y) fun ε hε => .of_forall fun i => (hValEq14 i).trans (le_add_of_nonneg_right hε.le)
  exact (constrained_value_le_val F hψ).trans hle

theorem exists_finite_hull_approximation {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily (labelHull y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlane, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlane) ⊆ K b) ∧
      constrainedValue F T y (fun b => convexHull ℝ (S b : Set EuclideanPlane)) ≤ constrainedValue F T y K + ε := by
  choose c hc hHullSub using fun b =>
    TensorPowers.exists_center_contract_subset_hull (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hCPos, hC⟩ := TensorPowers.exists_tensorPow_placementBound F.toTensorValuation T y c
  have hCAddEpsPos : 0 < C + ε := by linarith
  have hTauNonneg : 0 < ε / (C + ε) := div_pos hε hCAddEpsPos
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one hCAddEpsPos).2 (by linarith)
  choose S hNonempty11 hSK hsub using fun b => hHullSub b _ hTauNonneg hτ1
  refine ⟨S, fun b => ⟨hNonempty11 b, hSK b⟩, ?_⟩
  have h1 := constrained_value_interpolation_le F h0 hy hK hc hC hTauNonneg.le hτ1
    (P := fun b => convexHull ℝ (S b : Set EuclideanPlane))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := exists_constrained_minimizer F h0 hy hK
  have hKValueNonneg : 0 ≤ constrainedValue F T y K := e ▸ ψ.nonneg2 _ _
  have hEpsRatioMulCLeEps : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hCAddEpsPos]; nlinarith
  nlinarith [mul_nonneg hTauNonneg.le hKValueNonneg]
end

end AuxiliaryTheory.PlanarValuation
