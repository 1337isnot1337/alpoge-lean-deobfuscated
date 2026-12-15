/- Reading edition
Shows that nondegenerate maps are surjective and depend only on their fibres, that
splitting by a predicate gives independence, and that digitwise combinations with
invertible matrices preserve residue partitions and nondegeneracy.
-/

module

public import P.AuxiliaryBounds.P.PencilCombinationSums

public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
export _root_.AuxiliaryTheory.PrimeCoordinates.Indep (mono symm)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (exists_flatSubcone_of_indep digits_bijective finsetBoxSum_zero finset_box_sum_insert_of_flat reduce_eq_castHom nondegenerate_family_iff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

section AuxLemmas9

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → SampleDomain → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem Uniform2.surjective {Z : SampleDomain → Γ} (h : Uniform2 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [prob, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem Uniform2.of_same_fibres {Z Z' : SampleDomain → Γ} (h : Uniform2 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    Uniform2 Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using Locality.nondegenerate_comp_equiv h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem nondegenerate_split_family (he : Uniform2 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    Uniform2 (pair2 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  Locality.nondegenerate_comp_equiv he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem indep_of_complementary_coordinates (he : Uniform2 fun ω a => e a ω) (P : τ → Prop) {Z : SampleDomain → Δ} {Z' : SampleDomain → Θ}
    (hDataZ : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (nondegenerate_pair_iff.1 (nondegenerate_split_family he P)).2.2
    (fun ω ω' hw => hDataZ ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem nondegenerate_fin_two_iff_pair {E₁ E₂ : SampleDomain → Γ} : (Uniform2 fun ω α => ![E₁, E₂] α ω) ↔ Uniform2 (pair2 E₁ E₂) := by
  refine ⟨fun h => Locality.nondegenerate_comp_equiv h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert Locality.nondegenerate_comp_equiv h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]

theorem partition_element_eq_box_sum_of_fibres (he : Uniform2 fun ω a => e a ω) (s : Finset τ) {Z : SampleDomain → Δ}
    (hDataZ : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    partitionValue W Z = coneSum s fun a => partitionValue W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := exists_flatSubcone_of_indep (nondegenerate_family_iff.1 he).2 (x := fun a => partitionValue W (e a))
    fun a => ⟨polar_partitionElement ((nondegenerate_family_iff.1 he).1 a).1, partitionElement_fixedByStabilizer ((nondegenerate_family_iff.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [finsetBoxSum_zero (by simp), partitionElement_eq_of_refines (Z' := fun _ : SampleDomain => ())
      (fun ω ω' _ => (hDataZ ω ω').2 (by simp)) (fun _ _ _ => rfl), partitionElement_const]
  | insert a s ha ih =>
    rw [finset_box_sum_insert_of_flat hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (partitionElement_pair_of_indep (indep_of_complementary_coordinates he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact partitionElement_eq_of_refines (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem gram_partition_pair_of_indep {Z : SampleDomain → Δ} {Z' : SampleDomain → Θ} (h : Indep Z Z') {y : W.M.F} (hy : Invariant2 Z y) :
    pairing2 y (partitionValue W (pair2 Z Z')) = pairing2 y (partitionValue W Z) ∧ pairing2 y (partitionValue W Z') = 0 := by
  refine ⟨?_, by rw [inner_comm]; exact gram_eq_zero_of_indep (Indep.symm h) (polar_partitionElement h.2.1) (partitionElement_fixedByStabilizer h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := indep_product_formulas (Indep.symm h) (x := partitionValue W Z') (x' := 0) (y := partitionValue W Z) (y' := y)
    (polar_partitionElement h.2.1) (fun _ _ => by rw [inner_comm, inner_zero_right2])
    (by simpa using polar_partitionElement h.2.1) (partitionElement_fixedByStabilizer h.2.1) (fun g _ => action_zero g) (partitionElement_fixedByStabilizer h.1) hy
  rw [box_comm 0 y, box_zero, inner_zero_right2, zero_add] at hip
  rw [(partitionElement_pair_of_indep h).1, box_comm, inner_comm, hip, inner_comm]

end AuxLemmas9

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem mod_pow_eq_iff_digits_eq (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← mod_pow_eq_iff_digits_eq p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem prefix_eq_iff_slot_compression_eq {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    reduce2 p i x = reduce2 p i y ↔ ∀ k < i, slotCompression p k x = slotCompression p k y := by
  simp only [reduce2, slotCompression, ZMod.natCast_eq_natCast_iff']
  exact mod_pow_eq_iff_digits_eq p x.val y.val i

def digitwiseLinearCombination (a : σ → ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (digits_bijective n)).symm fun i : Fin n => digitLinearCombination i a E ω

theorem slot_compression_digitwise_linear_combination (a : σ → ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    slotCompression p i ∘ digitwiseLinearCombination a E = digitLinearCombination i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (digits_bijective (p := p) n)).apply_symm_apply
    (fun j : Fin n => digitLinearCombination j a E ω)) ⟨i, hi⟩

def SamePrefixFibres (E L : σ → SampleDomain → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, reduce2 p i (E α ω) = reduce2 p i (E α ω')) ↔ ∀ α, reduce2 p i (L α ω) = reduce2 p i (L α ω')

variable [DecidableEq σ] {E L : σ → SampleDomain → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem SamePrefixFibres.nsmul_eq_zero_of_mem_kernel (h : SamePrefixFibres E L) (ω ω' : SampleDomain) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [reduce_self, funext_iff] using h n le_rfl ω ω'

theorem SamePrefixFibres.exists_uniform_multiplier_of_lifts (h : SamePrefixFibres E L) (hE : Uniform2 fun ω α => E α ω) : Uniform2 fun ω α => L α ω :=
  hE.of_same_fibres h.nsmul_eq_zero_of_mem_kernel

theorem same_prefix_fibres_matrix (E : σ → SampleDomain → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    SamePrefixFibres E fun α => ratio_scalar_descends (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => reduce2 p i (ratio_scalar_descends (g α) E ω)) = M.mulVec fun β => reduce2 p i (E β ω) := by
    intro ω; funext α
    simp only [ratio_scalar_descends, reduce_eq_castHom hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem slot_compression_zero_eq_cast2 (x : ZMod (p ^ (n + 1))) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, slotCompression, pow_zero, Nat.div_one]

theorem same_prefix_fibres_digitwise_matrix (E : σ → SampleDomain → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    SamePrefixFibres E fun α => digitwiseLinearCombination (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => slotCompression p k (digitwiseLinearCombination (g α) E ω)) = M.mulVec fun β => slotCompression p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := slotCompression p k), slot_compression_digitwise_linear_combination _ _ hk]
    simp only [digitLinearCombination, ratio_scalar_descends, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, slot_compression_zero_eq_cast2]
  have hk : ∀ k < i, ((∀ α, slotCompression p k (digitwiseLinearCombination (g α) E ω) = slotCompression p k (digitwiseLinearCombination (g α) E ω')) ↔
      ∀ β, slotCompression p k (E β ω) = slotCompression p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [prefix_eq_iff_slot_compression_eq hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem nondegenerate_digit_family (hE : Uniform2 fun ω α => E α ω) :
    Uniform2 fun ω (a : σ × Fin n) => (slotCompression p a.2 ∘ E a.1) ω :=
  Locality.nondegenerate_comp_equiv hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (digits_bijective (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
