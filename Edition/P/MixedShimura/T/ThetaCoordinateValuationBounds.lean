/- Reading edition
Computes coordinates of lattice points embedded from the smaller index, records shift
rules for theta-function axioms, and proves polynomial valuation bounds for truncated
theta values over bounded upper coordinates.
-/

import P.Siegel.S.SymplecticPairingAndLogRatio
import P.Siegel.G.GaloisActionOnThetaValues
import P.MixedShimura.T.ThetaHeightAndDependencePrinciples
import P.MixedShimura.V.ValuationBoundForTruncatedPowerSpans

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
variable {g r M : ℕ}

@[simp] theorem geometric_point_inl_cast (η : AuxVar2 g) (i : Fin g) : toGeometricPoint3 (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [toGeometricPoint3, e3]
@[simp] theorem geometric_point_inr_cast (η : AuxVar2 g) (i : Fin g) : toGeometricPoint3 (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [toGeometricPoint3, e3]
@[simp] theorem geometric_point_inl_nat_add (η : AuxVar2 g) (i : Fin r) : toGeometricPoint3 η (.inl (Fin.natAdd g i)) = 0 := by simp [toGeometricPoint3, e3]
@[simp] theorem geometric_point_inr_nat_add (η : AuxVar2 g) (i : Fin r) : toGeometricPoint3 η (.inr (Fin.natAdd g i)) = 0 := by simp [toGeometricPoint3, e3]
theorem cast_add_ne_nat_add3 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem ext_of_four_parts {α : Type} {a b : SymplecticIndex (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def geometricPointLinear (r : ℕ) : AuxVar2 g →ₗ[ℤ] AuxVar2 (g + r) where
  toFun := toGeometricPoint3
  map_add' a b := ext_of_four_parts (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := ext_of_four_parts (by simp) (by simp) (by simp) (by simp)
theorem to_geometric_point_add (a b : AuxVar2 g) : toGeometricPoint3 (r := r) (a + b) = toGeometricPoint3 a + toGeometricPoint3 b := (geometricPointLinear r).map_add a b
theorem embed_zsmul (k : ℤ) (a : AuxVar2 g) : toGeometricPoint3 (r := r) (k • a) = k • toGeometricPoint3 a := (geometricPointLinear r).map_smul k a
def up (m : Fin r → ℤ) : AuxVar2 (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def prob (a : AuxVar2 (g + r)) : AuxVar2 g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem aux_var_decomposition (a : AuxVar2 (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + toGeometricPoint3 (prob a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  ext_of_four_parts (by simp [up, prob, low, Pi.single_apply, cast_add_ne_nat_add3]) (by simp [up, prob, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem up_eq_sum_single (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  ext_of_four_parts (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def pairIndicator3 (o : UpperIndex r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem scaled_value_eq_normalized_coefficient (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (o : UpperIndex r) (c : LayeredIndex g M) :
    hom_isSaturated_mono (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (pairIndicator3 o) + (4 * L : ℤ) • toGeometricPoint3 fun i => ((c i : ℕ) : ℤ)) =
      F.embed2 (MixedShimura2.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [hom_isSaturated_mono, F.embed2, MixedShimura2.co.eq_1 M T (o, c)]
  congr 2
  refine ext_of_four_parts (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, pairIndicator3]
    | some p =>
      simp only [up, pairIndicator3, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, geometric_point_inr_nat_add, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem truncated_theta_smul_eq {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (a : AuxVar2 (g + r)) :
    hom_isSaturated_mono (q * L) c₀ T ((q : ℤ) • a) = hom_isSaturated_mono L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [hom_isSaturated_mono, hom_isSaturated_mono]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem theta_axioms_const_mul {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : AuxVar2 (g + r) → F} (S : ThetaValueAxioms h ζ u) {c : F} (c0 : c ≠ 0) :
    ThetaValueAxioms h ζ fun a => c * u a :=
  ⟨ValuationGaloisDescent.scheme_const_mul S.pure c, fun a => by rw [S.even], fun a n => by rw [S.remaining_condition, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.exists_complex_compatible_form a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem theta_axioms_of_mem (hyPolar : ThetaTorsionAxiomsStatement) {L : ℕ} (hL : 0 < L) (c₀ : LayeredIndex g M) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (n0 : MixedShimura2.co M T (none, c₀) ≠ 0) : ThetaValueAxioms (2 * (L : ℤ)) (intToComplex (2 * L)) (hom_isSaturated_mono L c₀ T) := by
  have S := hyPolar g r (2 * L) (by omega) T hT
  have e : hom_isSaturated_mono L c₀ T = fun a => (MixedShimura2.co M T (none, c₀))⁻¹ * rankStructure T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [hom_isSaturated_mono, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact theta_axioms_const_mul S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxVar2 (g + r) → F}
theorem shift_low_eq_root_mul (S : ThetaValueAxioms h ζ u) (j : Fin r) (k : ℤ) (a : AuxVar2 (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * toFamily2 (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * toFamily2 (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.map_add_mul2]
      congr 2; rw [ValuationGaloisDescent.pairing_add_right2, ValuationGaloisDescent.pairing_smul_right4, ValuationGaloisDescent.pairing_self3]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.map_add_mul2, ValuationGaloisDescent.pairing_add_right2, ValuationGaloisDescent.pairing_smul_right4, ValuationGaloisDescent.pairing_self3, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem exists_phase_of_low_shift (S : ThetaValueAxioms h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : AuxVar2 (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, shift_low_eq_root_mul S, hn, ← mul_assoc, ← S.pure.map_add_mul2,
      mul_assoc d, ← mul_add]⟩
end

theorem exists_theta_valuation_growth (hyPolar : ThetaTorsionAxiomsStatement) (tr : HasPairedFlagTransfer) : ∃ e : ℕ, ∀ g r M (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, hom_isSaturated_mono (M * L) c₀ T a ∈ A) →
    (∀ k, intToComplex (2 * (M * L)) k ∈ A ∧ ν (intToComplex (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (SymplecticIndex g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : AuxVar2 (g + r), ∃ m : AuxVar2 g, ν (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) ≠ 0) →
    (∀ c, ν (F.embed2 (MixedShimura2.co M) (none, c₀) T c) ≤ B) →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.embed2 (MixedShimura2.co M) (none, c₀) T c)) → ∀ (a : AuxVar2 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (hom_isSaturated_mono (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : AuxVar2 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB hFixed hWeighted mul hDegree nz hInd ⟨U, ⟨⟨U₀, hNeg, hSq⟩, hScaled⟩, lo⟩ a n hn
  have relativeMass : 0 < M * L := Nat.mul_pos hM hL
  have S := theta_axioms_of_mem hyPolar relativeMass c₀ hT n0
  have co := scaled_value_eq_normalized_coefficient hM hL c₀ T
  generalize hom_isSaturated_mono (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have hLEq : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : AuxVar2 (g + r) → Γ := fun a => ν (u a)
  have hPhiEq : ∀ {a b k}, u a = intToComplex (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (hWeighted k).1 _ (hFixed b), (hWeighted k).2, one_mul]
  have red : ∀ (a : AuxVar2 (g + r)) (m : AuxVar2 g), ∃ c : SymplecticIndex g → Fin 4, φ (a + l • toGeometricPoint3 m) = φ (a + l • toGeometricPoint3 fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (hPhiEq (S.remaining_condition _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, to_geometric_point_add, embed_zsmul]; module
  choose cm hMaxBound12 using fun a : AuxVar2 (g + r) => Finite.exists_max fun c : SymplecticIndex g → Fin 4 => φ (a + l • toGeometricPoint3 fun i => ((c i : ℕ) : ℤ))
  let ψ : AuxVar2 (g + r) → Γ := fun a => φ (a + l • toGeometricPoint3 fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : AuxVar2 (g + r)) (m : AuxVar2 g), φ (a + l • toGeometricPoint3 m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (hMaxBound12 a c)
  have hPhiLePsi : ∀ a, φ a ≤ ψ a := fun a => by simpa [show toGeometricPoint3 (r := r) (0 : AuxVar2 g) = 0 from (geometricPointLinear r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (pairIndicator3 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := hInd (o, fun i => ⟨q * cm ((-(4 * l)) • up (pairIndicator3 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [hLEq, mul_smul, ← embed_zsmul, ← hLEq]
    rfl
  have hSmulZero : (-(4 * l)) • up (g := g) (pairIndicator3 (none : UpperIndex r)) = 0 :=
    ext_of_four_parts (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, pairIndicator3])
  obtain ⟨-, t2, hTrace, hBound⟩ := tr _ _ Γ (l • geometricPointLinear r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have hProdMem : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (hFixed a) (hFixed b)) (hFixed c)) (hFixed d), by
          rw [mul _ (mul_mem (mul_mem (hFixed a) (hFixed b)) (hFixed c)) _ (hFixed d), mul _ (mul_mem (hFixed a) (hFixed b)) _ (hFixed c),
            mul _ (hFixed a) _ (hFixed b)]⟩
      obtain ⟨i, hi⟩ := hDegree _ (hProdMem a b c d).1 _ (fun i => mul_mem (hWeighted _).1 (hProdMem _ _ _ _).1) (S.exists_complex_compatible_form a b c d y h)
      rw [(hProdMem _ _ _ _).2, mul _ (hWeighted _).1 _ (hProdMem _ _ _ _).1, (hWeighted _).2, one_mul, (hProdMem _ _ _ _).2, mul_smul] at hi
      exact ⟨basisThreePointLimit i, hi⟩, le, fun a => ⟨_, rfl⟩, hSmulZero ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := hNeg.2 m
      choose k hk using h
      have := lo _ (hSq c hc)
      rw [← co, hSmulZero, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • toGeometricPoint3 _
      rw [← embed_zsmul, ← embed_zsmul, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have hOneLeKB : 1 ≤ K * B := one_le_mul hK hB
  have hPsiBounds : ∀ o, ψ ((-(4 * l)) • up (pairIndicator3 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (pairIndicator3 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ hOneLeKB)), by
      obtain ⟨c, hc⟩ := hScaled o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((hPhiLePsi _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • toGeometricPoint3 _ = _
      rw [embed_zsmul, ← hl']; module⟩
  have e1 : ∀ i : Fin r, pairIndicator3 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [pairIndicator3, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (pairIndicator3 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine ext_of_four_parts (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, pairIndicator3, a1, h.ne]
    · simp [up, pairIndicator3, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := hBound r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ hOneLeKB)) (fun i => e1 i ▸ hPsiBounds _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ hPsiBounds _
      · rw [add_comm]; exact e2 i' i h ▸ hPsiBounds _) (by simpa [hN'] using hn)
  have hSumEq : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [up_eq_sum_single fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [hSumEq] at s1 s2
  have sh : ∀ m : AuxVar2 g, φ (N • a + l • toGeometricPoint3 m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • toGeometricPoint3 m) := fun m => by
    obtain ⟨k, hk⟩ := exists_phase_of_low_shift S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • toGeometricPoint3 m + (2 * (2 * l)) • toGeometricPoint3 (prob a))
    refine Eq.trans (congrArg φ ?_) ((hPhiEq hk).trans (hPhiEq (S.remaining_condition _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', aux_var_decomposition a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨hAdLeft, hAdRight⟩ := hTrace a N
  have hNSqNe : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ hOneLeKB ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero hNSqNe
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(hPhiLePsi a).trans (le_of_pow_le_pow_left₀ hNSqNe zero_le' (hAdLeft.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' hNSqNe).1 (s2.trans ((mul_le_mul' le_rfl hAdRight).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl

theorem root_of_unity_pow_eq_one2 {l : ℕ} (hl : 0 < l) (k : ℤ) : intToComplex (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [FrobeniusInputs.rootOfUnity_eq_ex_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (FrobeniusInputs.isPrimitiveRoot_ex_inv (by positivity)).pow_eq_one, _root_.one_zpow]

theorem exists_uniform_shifted_valuation_bound (hyPolar : ThetaTorsionAxiomsStatement) (tr : HasPairedFlagTransfer) : ∃ e : ℕ, ∀ g r M (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.embed2 (MixedShimura2.co M) (none, c₀) T c) ≤ B) →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.embed2 (MixedShimura2.co M) (none, c₀) T c)) → ∀ (a : AuxVar2 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (hom_isSaturated_mono (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : AuxVar2 g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := by
  obtain ⟨e, h⟩ := exists_theta_valuation_growth hyPolar tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have relativeMass : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, root_of_unity_pow_eq_one2 relativeMass, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (theta_axioms_of_mem hyPolar relativeMass c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [embed_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩

theorem sum_abs_upper_tail_zsmul_le {a : AuxVar2 (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem theta_valuation_bound_holds (hyPolar : ThetaTorsionAxiomsStatement) (tr : HasPairedFlagTransfer) : TruncatedSpanValuationBound := by
  obtain ⟨e, h⟩ := exists_uniform_shifted_valuation_bound hyPolar tr
  refine ⟨e, fun g r M c₀ hC hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ hC) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (sum_abs_upper_tail_zsmul_le M ha)).1
  rwa [truncated_theta_smul_eq hM, v2, inv_one, one_pow, mul_one] at this

end MixedShimura2.Special2.K
