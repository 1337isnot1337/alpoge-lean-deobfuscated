/- Reading edition
Uses a measurable cutoff and uniform paired coordinates to rewrite a box sum involving a
coordinate difference in terms of pointwise profile maxima and minima. The cutoff
hypotheses compare the two profiles after subtracting the cutoff and after taking minima
with it. Names left unchanged assert false mathematics. The private names
`nondegenerate_surjective_add_map3`, `nondegenerate_pair_coord3` and
`nondegenerate_sum_elim_of_pair` state uniformity. The name `hProductBound7` states
uniformity of a pair, not a product bound. The names `one_le_I_two` and
`alpha_add_three_le_two_pow_I_two` state pairing equalities.
-/

module

public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2
import P.Auxiliary.B.BoxMidpointGramIdentities
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.CoordinateModels.W.WindowSchemeGeneratorCone
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.ProfileMaxMinIdentity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

section Geometry
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

private theorem lipschitz_box_right (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := dist_box_eq_of_compatible x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem box_assoc_of_flat_replacement {𝒦 : Set X} (hCone : FlatSubcone 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : norm2 f = norm2 f') (hef : pairing2 e f = pairing2 e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : pairing2 (e ⊞₂ g) (f' ⊞₂ g) = pairing2 e f' + pairing2 e g + pairing2 f' g + pairing2 g g := by
    rw [hCone.add _ hf' _ hg _ (hCone.box _ he _ hg), inner_comm _ f', inner_comm _ g, hCone.add _ he _ hg _ hf',
      hCone.add _ he _ hg _ hg, inner_comm f' e, inner_comm f' g, inner_comm g e]
    ring
  have a2 : pairing2 e (f' ⊞₂ g) = pairing2 e f' + pairing2 e g := hCone.add _ hf' _ hg _ he
  have hGramEq7 : pairing2 f g = pairing2 f' g := by
    have h1 := normOf_box_sq f g
    rw [hfg, normOf_box_sq, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := dist_sq_eq_norm_sq_sub_inner (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := dist_sq_eq_norm_sq_sub_inner e f
    rw [normOf_box_sq, normOf_box_sq, a1, ← inner_self g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := map_geodesic_of_dist_eq (lipschitz_box_right g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : interp e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← mid_eq_half_smul_box]; rfl
    have hMidpointEq : interp (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← mid_eq_half_smul_box]; rfl
    rw [m1, hMidpointEq, hfg] at hm
    exact hm
  have hq : pairing2 (e ⊞₂ f) g = pairing2 e g + pairing2 f g := by
    have h1 := congrArg (fun x => norm2 x ^ 2) hm'
    simp only [normOf_box_sq, normOf_smul, inner_smul_left2, mul_pow] at h1
    rw [a1, inner_self g] at h1
    have hn2 : norm2 f ^ 2 = norm2 f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [hGramEq7]
    linarith
  refine eq_add_of_norm_le ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 ?_)
    rw [normOf_box_sq, normOf_box_sq, normOf_box_sq, normOf_box_sq, a2, hq, hn, hef, hGramEq7]
    ring
  · have hGramESumLe : pairing2 e (e ⊞₂ f) + pairing2 e g ≤ pairing2 (e ⊞₂ f ⊞₂ g) e := by
      rw [inner_comm _ e]; exact inner_box_left_of_compatible e _ g
    have hGramPairSumLe : pairing2 (f' ⊞₂ g) (e ⊞₂ f) + pairing2 (f' ⊞₂ g) g ≤ pairing2 (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [inner_comm _ (f' ⊞₂ g)]; exact inner_box_left_of_compatible _ _ g
    have hGramEFAddLe : pairing2 (e ⊞₂ f) f + pairing2 (e ⊞₂ f) g ≤ pairing2 (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, inner_comm (f ⊞₂ g)]; exact inner_box_left_of_compatible _ f g
    have c1 : pairing2 e (e ⊞₂ f) = norm2 e ^ 2 + pairing2 e f := MetricCone2.gram_box_self_right e f
    have c2 : pairing2 (e ⊞₂ f) f = norm2 f ^ 2 + pairing2 f e := by
      rw [inner_comm, box_comm]; exact MetricCone2.gram_box_self_right f e
    have hGramPairGEq : pairing2 (f' ⊞₂ g) g = norm2 g ^ 2 + pairing2 g f := by
      rw [← hfg, inner_comm, box_comm]; exact MetricCone2.gram_box_self_right g f
    rw [normOf_box_sq, normOf_box_sq, a2]
    rw [hq] at hGramEFAddLe
    have hn2 : norm2 f ^ 2 = norm2 f' ^ 2 := by rw [hn]
    have one_le_I_two := inner_comm f e
    have alpha_add_three_le_two_pow_I_two := inner_comm g f
    linarith

end Geometry

section BasicLemmas

private theorem is_decreasing_profile_tsub {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : ZeroEstimates.IsDecreasingProfile n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem decreasing_profile_min_cutoff {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : ZeroEstimates.IsDecreasingProfile n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem max_min_cutoff_identities (hTsubLe : b - c ≤ a - c) (hMinLe : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at hMinLe; exact (le_min_iff.1 hMinLe).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 hTsubLe
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at hTsubLe; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 hTsubLe)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at hMinLe; exact hMinLe
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end BasicLemmas

section Cones
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem nondegenerate_surjective_add_map3 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : SampleDomain → Γ₀} (hX : Uniform2 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : SampleDomain → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : Uniform2 Y := by
  have hYEqComp : Y = f ∘ X := funext hY
  rw [hYEqComp]
  exact hX.comp (uniform_fibers_surjective_add_hom f hf)

private theorem nondegenerate_pair_coord3 {X Y : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) (α : σ) :
    Uniform2 (pair2 (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem nondegenerate_sum_elim_of_pair {X Y : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) :
    Uniform2 fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (uniform_fibers_equiv (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem uniform_left_of_pair {X Y : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) : Uniform2 X :=
  nondegenerate_surjective_add_map3 h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem exists_flat_subcone_of_uniform_pair {X Y : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile n a → ZeroEstimates.layeredDigitSum S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile n a → ZeroEstimates.layeredDigitSum S n a (fun ω => Y ω α) ∈ ℒ) ∧
      partitionValue W X ∈ ℒ ∧ partitionValue W Y ∈ ℒ := by
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun x ω => Sum.elim (X ω) (Y ω) x) (nondegenerate_sum_elim_of_pair h)
  have hX : Uniform2 X := uniform_left_of_pair h
  have hY : Uniform2 Y := nondegenerate_surjective_add_map3 h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, hFlatSubcone, fun α a ha => hmem (Sum.inl α) _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S ha),
    fun α a ha => hmem (Sum.inr α) _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S ha), ?_, ?_⟩
  · rw [partitionElement_eq_boxSum (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact hFlatSubcone.finsetBoxSum_mem fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [partitionElement_eq_boxSum (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact hFlatSubcone.finsetBoxSum_mem fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem profile_sum_mem_flat_subcone {ℒ : Set W.M.F} (hFlatSubcone : FlatSubcone ℒ) {X : SampleDomain → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile n a → ZeroEstimates.layeredDigitSum S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroEstimates.IsDecreasingProfile n (a α)) : ZeroEstimates.Cone.coneSum2 S n a X ∈ ℒ :=
  hFlatSubcone.finsetBoxSum_mem fun α _ => hm α _ (ha α)

private theorem profile_box_invariant_unit_shear {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroEstimates.IsDecreasingProfile n (a α))
    (hb : ∀ α, ZeroEstimates.IsDecreasingProfile n (b α)) (hab : ∀ α m, ∀ μ ∈ admissibleWindow p, a α m μ ≤ b α m μ)
    {X Y Z : SampleDomain → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (hDataZ : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : Uniform2 (pair2 X Y)) (hUniformZY : Uniform2 (pair2 Z Y)) :
    ZeroEstimates.Cone.coneSum2 S n a Z ⊞₂ ZeroEstimates.Cone.coneSum2 S n b Y = ZeroEstimates.Cone.coneSum2 S n a X ⊞₂ ZeroEstimates.Cone.coneSum2 S n b Y := by
  obtain ⟨ℒ, hFlatSubcone, hX, hY, -⟩ := exists_flat_subcone_of_uniform_pair S hXY
  obtain ⟨ℒ', hConePrimeSpec, hZ', hY', -⟩ := exists_flat_subcone_of_uniform_pair S hUniformZY
  simp only [ZeroEstimates.Cone.coneSum2]
  rw [← hConePrimeSpec.finsetBoxSum_box (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← hFlatSubcone.finsetBoxSum_box (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine finsetBoxSum_congr fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ admissibleWindow p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := ZeroEstimates.Cone.layeredDigitSum_shear_invariant S (ha α) (hb α) 0 hle β χ (nondegenerate_pair_coord3 hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [hDataZ]
  rw [hz]
  exact key

private theorem profile_sum_sum_elim_eq_box {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroEstimates.IsDecreasingProfile n (a α))
    (hb : ∀ α, ZeroEstimates.IsDecreasingProfile n (b α)) {X Y : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) :
    ZeroEstimates.Cone.coneSum2 S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      ZeroEstimates.Cone.coneSum2 S n a X ⊞₂ ZeroEstimates.Cone.coneSum2 S n b Y :=
  ZeroEstimates.Cone.cone_sum_sum_type_split S (by rintro (α | α); exacts [ha α, hb α]) (nondegenerate_sum_elim_of_pair h)

private theorem gram_paired_profile_boxes {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroEstimates.IsDecreasingProfile n (a α))
    (hb : ∀ α, ZeroEstimates.IsDecreasingProfile n (b α)) (ha' : ∀ α, ZeroEstimates.IsDecreasingProfile n (a' α)) (hb' : ∀ α, ZeroEstimates.IsDecreasingProfile n (b' α))
    {X Y : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) :
    pairing2 (ZeroEstimates.Cone.coneSum2 S n a X ⊞₂ ZeroEstimates.Cone.coneSum2 S n b Y) (ZeroEstimates.Cone.coneSum2 S n a' X ⊞₂ ZeroEstimates.Cone.coneSum2 S n b' Y) =
      ∑ α, ZeroEstimates.Cone.blockMinGram p n (a α) (a' α) + ∑ α, ZeroEstimates.Cone.blockMinGram p n (b α) (b' α) := by
  have hs : ∀ x, ZeroEstimates.IsDecreasingProfile n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, ZeroEstimates.IsDecreasingProfile n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← profile_sum_sum_elim_eq_box S ha hb h, ← profile_sum_sum_elim_eq_box S ha' hb' h,
    ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (nondegenerate_sum_elim_of_pair h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem profile_sum_congr_on_window {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ admissibleWindow p, a α m μ = b α m μ)
    (X : SampleDomain → σ → ZMod (p ^ n)) : ZeroEstimates.Cone.coneSum2 S n a X = ZeroEstimates.Cone.coneSum2 S n b X := by
  unfold ZeroEstimates.Cone.coneSum2 ZeroEstimates.layeredDigitSum
  refine finsetBoxSum_congr fun α _ => finsetBoxSum_congr fun m _ => ?_
  congr 1
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem block_gram_eq_of_product_eq {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ admissibleWindow p, a i μ * b i μ = a i μ * b' i μ) :
    ZeroEstimates.Cone.blockMinGram p n a b = ZeroEstimates.Cone.blockMinGram p n a b' := by
  unfold ZeroEstimates.Cone.blockMinGram
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold logInner
  congr 1
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem profile_box_max_min_identity (hW : ZeroEstimates.StandardWindowConventions) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, ZeroEstimates.IsDecreasingProfile n (ξ₁ α))
    (h₂ : ∀ α, ZeroEstimates.IsDecreasingProfile n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ admissibleWindow p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ admissibleWindow p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (hTsubLe : ∀ α i, ∀ μ ∈ admissibleWindow p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (hMinLe : ∀ α i, ∀ μ ∈ admissibleWindow p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : SampleDomain → σ → ZMod (p ^ n)} (hProductBound7 : Uniform2 (pair2 A Δ)) :
    (ZeroEstimates.Cone.coneSum2 S n ξ₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • partitionValue W Δ =
      ZeroEstimates.Cone.coneSum2 S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (ZeroEstimates.Cone.coneSum2 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • partitionValue W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have hEOne : ∀ α, ZeroEstimates.IsDecreasingProfile n (e₁ α) := by rw [he₁]; exact fun α => is_decreasing_profile_tsub (h₁ α) (hc α)
  have hFOne : ∀ α, ZeroEstimates.IsDecreasingProfile n (f₁ α) := by rw [hf₁]; exact fun α => decreasing_profile_min_cutoff (h₁ α) (hc α)
  have hETwo : ∀ α, ZeroEstimates.IsDecreasingProfile n (e₂ α) := by rw [he₂]; exact fun α => is_decreasing_profile_tsub (h₂ α) (hc α)
  have hFTwo : ∀ α, ZeroEstimates.IsDecreasingProfile n (f₂ α) := by rw [hf₂]; exact fun α => decreasing_profile_min_cutoff (h₂ α) (hc α)
  set B : SampleDomain → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let fstHom2 := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let sndHom2 := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have hABUniform : Uniform2 (pair2 A B) := nondegenerate_surjective_add_map3 hProductBound7 (fstHom2.prod (fstHom2 - sndHom2))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [fstHom2, sndHom2]⟩) fun ω => by simp [pair2, fstHom2, sndHom2, hB]
  have hIndepBA : Uniform2 (pair2 B A) := nondegenerate_surjective_add_map3 hProductBound7 ((fstHom2 - sndHom2).prod fstHom2)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [fstHom2, sndHom2]⟩) fun ω => by simp [pair2, fstHom2, sndHom2, hB]
  have hNondegDeltaA : Uniform2 (pair2 Δ A) := nondegenerate_surjective_add_map3 hProductBound7 (sndHom2.prod fstHom2)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [fstHom2, sndHom2]⟩) fun ω => by simp [pair2, fstHom2, sndHom2]
  have hNondegDeltaB : Uniform2 (pair2 Δ B) := nondegenerate_surjective_add_map3 hProductBound7 (sndHom2.prod (fstHom2 - sndHom2))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [fstHom2, sndHom2]⟩) fun ω => by simp [pair2, fstHom2, sndHom2, hB]
  have hNondegBDelta : Uniform2 (pair2 B Δ) := nondegenerate_surjective_add_map3 hProductBound7 ((fstHom2 - sndHom2).prod sndHom2)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [fstHom2, sndHom2]⟩) fun ω => by simp [pair2, fstHom2, sndHom2, hB]
  have hAUniform : Uniform2 A := uniform_left_of_pair hProductBound7
  have hBUniform : Uniform2 B := uniform_left_of_pair hIndepBA
  have uD : Uniform2 Δ := uniform_left_of_pair hNondegDeltaA
  obtain ⟨coneAB, hConeAB, hConeABLeft, hConeABRight, -, -⟩ := exists_flat_subcone_of_uniform_pair S hABUniform
  obtain ⟨coneADelta, hConeADelta, hConeADeltaLeft, hConeADeltaRight, -, hDeltaMem3⟩ := exists_flat_subcone_of_uniform_pair S hProductBound7
  obtain ⟨coneDeltaB, hConeDeltaB, hConeDeltaBLeft, hConeDeltaBRight, hDeltaMemCone, -⟩ := exists_flat_subcone_of_uniform_pair S hNondegDeltaB
  have hG₂ : K • partitionValue W Δ ∈ coneADelta := hConeADelta.smul K _ hDeltaMem3
  have hScaledDeltaMem : K • partitionValue W Δ ∈ coneDeltaB := hConeDeltaB.smul K _ hDeltaMemCone
  have hXiOneSplit : ZeroEstimates.Cone.coneSum2 S n ξ₁ A = ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₁ A := by
    rw [← ZeroEstimates.Cone.cone_add_eq_join S hEOne hFOne hAUniform]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have hXiTwoSplit : ZeroEstimates.Cone.coneSum2 S n ξ₂ B = ZeroEstimates.Cone.coneSum2 S n e₂ B ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B := by
    rw [← ZeroEstimates.Cone.cone_add_eq_join S hETwo hFTwo hBUniform]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : ZeroEstimates.Cone.coneSum2 S n ξ₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n ξ₂ B =
      (ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n e₂ B) ⊞₂
        (ZeroEstimates.Cone.coneSum2 S n f₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B) := by
    rw [hXiOneSplit, hXiTwoSplit]
    exact hConeAB.box_box_comm2 (profile_sum_mem_flat_subcone S hConeAB hConeABLeft hEOne) (profile_sum_mem_flat_subcone S hConeAB hConeABLeft hFOne) (profile_sum_mem_flat_subcone S hConeAB hConeABRight hETwo)
      (profile_sum_mem_flat_subcone S hConeAB hConeABRight hFTwo)
  have hEPairEq : ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n e₂ B =
      ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n e₂ Δ := by
    have h := profile_box_invariant_unit_shear S hETwo hEOne (fun α m μ hμ => by simp only [he₁, he₂]; exact hTsubLe α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      hIndepBA hNondegDeltaA
    rw [box_comm, ← h, box_comm]
  have hFPairEq : ZeroEstimates.Cone.coneSum2 S n f₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B =
      ZeroEstimates.Cone.coneSum2 S n f₁ Δ ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B :=
    (profile_box_invariant_unit_shear S hFOne hFTwo (fun α m μ hμ => by simp only [hf₁, hf₂]; exact hMinLe α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) hABUniform hNondegDeltaB).symm
  have hff : (ZeroEstimates.Cone.coneSum2 S n f₁ Δ ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B) ⊞₂ K • partitionValue W Δ =
      (ZeroEstimates.Cone.coneSum2 S n f₂ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₁ Δ) ⊞₂ K • partitionValue W Δ := by
    have hle := ZeroEstimates.Cone.cone_sum_le_scaled_partition S hFTwo (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ hNondegBDelta
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [hConeDeltaB.box_assoc2 (profile_sum_mem_flat_subcone S hConeDeltaB hConeDeltaBLeft hFOne) (profile_sum_mem_flat_subcone S hConeDeltaB hConeDeltaBRight hFTwo) hScaledDeltaMem, ← hle,
      ← hConeADelta.box_assoc2 (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hFOne) (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hFTwo) hG₂,
      box_comm (ZeroEstimates.Cone.coneSum2 S n f₁ Δ)]
  have hn : norm2 (ZeroEstimates.Cone.coneSum2 S n f₁ Δ ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B) =
      norm2 (ZeroEstimates.Cone.coneSum2 S n f₂ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₁ Δ) := by
    have one_le_I_two := gram_paired_profile_boxes S hFOne hFTwo hFOne hFTwo hNondegDeltaB
    have alpha_add_three_le_two_pow_I_two := gram_paired_profile_boxes S hFTwo hFOne hFTwo hFOne hProductBound7
    rw [inner_self] at one_le_I_two alpha_add_three_le_two_pow_I_two
    exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (by rw [one_le_I_two, alpha_add_three_le_two_pow_I_two]; ring)
  have hef : pairing2 (ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n e₂ Δ)
      (ZeroEstimates.Cone.coneSum2 S n f₁ Δ ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ B) =
      pairing2 (ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n e₂ Δ)
        (ZeroEstimates.Cone.coneSum2 S n f₂ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₁ Δ) := by
    conv_lhs => rw [← hEPairEq, ← hFPairEq]
    rw [gram_paired_profile_boxes S hEOne hETwo hFOne hFTwo hABUniform, gram_paired_profile_boxes S hEOne hETwo hFTwo hFOne hProductBound7]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => block_gram_eq_of_product_eq fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (max_min_cutoff_identities (hTsubLe α i μ hμ) (hMinLe α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (max_min_cutoff_identities (hTsubLe α i μ hμ) (hMinLe α i μ hμ)).2.2.2
  have he : ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n e₂ Δ ∈ coneADelta :=
    hConeADelta.box _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hEOne) _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hETwo)
  have hf' : ZeroEstimates.Cone.coneSum2 S n f₂ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₁ Δ ∈ coneADelta :=
    hConeADelta.box _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hFTwo) _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hFOne)
  have hMaxMinAux := box_assoc_of_flat_replacement hConeADelta he hf' hG₂ hff hn hef
  have hmax : ZeroEstimates.Cone.coneSum2 S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      ZeroEstimates.Cone.coneSum2 S n e₁ A ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₂ A := by
    rw [← ZeroEstimates.Cone.cone_add_eq_join S hEOne hFTwo hAUniform]
    refine profile_sum_congr_on_window S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (max_min_cutoff_identities (hTsubLe α m μ hμ) (hMinLe α m μ hμ)).1
  have hMinEq : ZeroEstimates.Cone.coneSum2 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      ZeroEstimates.Cone.coneSum2 S n e₂ Δ ⊞₂ ZeroEstimates.Cone.coneSum2 S n f₁ Δ := by
    rw [← ZeroEstimates.Cone.cone_add_eq_join S hETwo hFOne uD]
    refine profile_sum_congr_on_window S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (max_min_cutoff_identities (hTsubLe α m μ hμ) (hMinLe α m μ hμ)).2.1
  rw [hq, hEPairEq, hFPairEq, hMaxMinAux, hmax, hMinEq, ← hConeADelta.box_assoc2 he hf' hG₂,
    ← hConeADelta.box_assoc2 (hConeADelta.box _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hEOne) _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hFTwo))
      (hConeADelta.box _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hETwo) _ (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hFOne)) hG₂,
    hConeADelta.box_box_comm2 (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hEOne) (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hETwo) (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaLeft hFTwo)
      (profile_sum_mem_flat_subcone S hConeADelta hConeADeltaRight hFOne)]

end ZetaTheory.IsSaturated2.ProfileMaxMinIdentity
