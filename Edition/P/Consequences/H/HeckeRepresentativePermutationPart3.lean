/- Reading edition
Proves existence and uniqueness of prime determinant Hecke representatives up to left
multiplication by SL2(ℤ), then derives their permutation under right multiplication.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults

open scoped MatrixGroups
open Matrix

private lemma hecke_index_eq_of_left_equiv {l : ℕ} (hl : l.Prime) {B₁ B₂ : Option (Fin l)}
    (δ : SL(2, ℤ)) (h : heckeMatrix l B₁ = δ.1 * heckeMatrix l B₂) : B₁ = B₂ := by
  have hDet29 : δ.1 0 0 * δ.1 1 1 - δ.1 0 1 * δ.1 1 0 = 1 := by
    have := δ.2
    rwa [Matrix.det_fin_two] at this
  have e : ∀ i j, heckeMatrix l B₁ i j = (δ.1 * heckeMatrix l B₂) i j := fun i j => by rw [h]
  have hlTwo : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
  have hnd : ∀ x : ℤ, (l : ℤ) * x ≠ 1 := fun x hx => by
    have h1 : (l : ℤ) ∣ 1 := ⟨x, hx.symm⟩
    have := Int.le_of_dvd one_pos h1
    omega
  rcases B₁ with _ | ⟨k₁, hk₁⟩ <;> rcases B₂ with _ | ⟨k₂, hk₂⟩
  · rfl
  · exfalso
    have hEntryRelation : (l : ℤ) = δ.1 0 0 := by
      simpa [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
    have hLowerLeftZero : (0 : ℤ) = δ.1 1 0 := by
      simpa [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] using e 1 0
    rw [← hLowerLeftZero, ← hEntryRelation] at hDet29
    exact hnd (δ.1 1 1) (by linarith)
  · exfalso
    have hEntryRelation : (1 : ℤ) = δ.1 0 0 * l := by
      simpa [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
    exact hnd (δ.1 0 0) (by linarith)
  · have hEntryRelation : (1 : ℤ) = δ.1 0 0 := by
      simpa [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
    have hLowerLeftZero : (0 : ℤ) = δ.1 1 0 := by
      simpa [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] using e 1 0
    have hkEq : (k₁ : ℤ) = δ.1 0 0 * k₂ + δ.1 0 1 * l := by
      simpa [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] using e 0 1
    rw [← hLowerLeftZero, ← hEntryRelation] at hDet29
    rw [← hEntryRelation] at hkEq
    have hq : δ.1 0 1 = 0 := by
      rcases lt_trichotomy (δ.1 0 1) 0 with hq | hq | hq
      · nlinarith
      · exact hq
      · nlinarith
    rw [hq] at hkEq
    simp only [Option.some.injEq, Fin.mk.injEq]
    omega

private lemma exists_sl_mul_eq_hecke_matrix {l : ℕ} (hl : l.Prime) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det = l) : ∃ (δ : SL(2, ℤ)) (B : Option (Fin l)), δ.1 * M = heckeMatrix l B := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, M = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  rw [Matrix.det_fin_two_of] at hM
  obtain ⟨a₀, ha⟩ := Int.gcd_dvd_left a c
  obtain ⟨c₀, hc⟩ := Int.gcd_dvd_right a c
  have hGcd := Int.gcd_eq_gcd_ab a c
  set g := Int.gcd a c with hg
  set x := Int.gcdA a c
  set y := Int.gcdB a c
  have hlNe : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha hc
    rw [ha, hc] at hM
    exact hlNe (by linarith)
  have hunit : x * a₀ + y * c₀ = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    nth_rewrite 2 [hGcd]
    rw [ha, hc]
    ring
  have hs : (g : ℤ) * (a₀ * d - b * c₀) = l := by
    rw [← hM, ha, hc]
    ring
  have hgl : g ∣ l := by
    have : (g : ℤ) ∣ (l : ℤ) := ⟨_, hs.symm⟩
    exact_mod_cast this
  let δ₀ : SL(2, ℤ) := ⟨!![x, y; -c₀, a₀], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hδ₀ : δ₀.1 * !![a, b; c, d] = !![(g : ℤ), x * b + y * d; 0, a₀ * d - b * c₀] := by
    have hBezout2 : x * a + y * c = g := by linear_combination -hGcd
    have hComb : -c₀ * a + a₀ * c = 0 := by linear_combination (-c₀) * ha + a₀ * hc
    have hRing : -c₀ * b + a₀ * d = a₀ * d - b * c₀ := by ring
    rw [show δ₀.1 = !![x, y; -c₀, a₀] from rfl, Matrix.mul_fin_two, hBezout2, hComb, hRing]
  rcases hl.eq_one_or_self_of_dvd g hgl with h1 | h1
  ·
    have hDetRelation2 : a₀ * d - b * c₀ = l := by rw [h1] at hs; simpa using hs
    set t := x * b + y * d
    have hlPos : (0 : ℤ) < l := by exact_mod_cast hl.pos
    have hModNonneg : 0 ≤ t % l := Int.emod_nonneg t hlNe
    have hModLt : t % l < l := Int.emod_lt_of_pos t hlPos
    let T : SL(2, ℤ) := ⟨!![1, -(t / l); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨T * δ₀, some ⟨(t % l).toNat, by omega⟩, ?_⟩
    rw [show (T * δ₀).1 = T.1 * δ₀.1 from rfl, Matrix.mul_assoc, hδ₀, h1, hDetRelation2]
    have hModDef : t % l = t - l * (t / l) := Int.emod_def t l
    have hcomm : (l : ℤ) * (t / l) = t / l * l := mul_comm _ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    omega
  ·
    have hDetRelation2 : a₀ * d - b * c₀ = 1 := by
      rw [h1] at hs
      exact mul_left_cancel₀ hlNe (by rw [hs, mul_one])
    set t := x * b + y * d
    let T : SL(2, ℤ) := ⟨!![1, -t; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨T * δ₀, none, ?_⟩
    rw [show (T * δ₀).1 = T.1 * δ₀.1 from rfl, Matrix.mul_assoc, hδ₀, h1, hDetRelation2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem hecke_matrix_right_mul_perm (l : ℕ) (hl : l.Prime) (g : SL(2, ℤ)) :
    ∃ e : Equiv.Perm (Option (Fin l)), ∀ B, ∃ γ : SL(2, ℤ),
      heckeMatrix l B * g.1 = γ.1 * heckeMatrix l (e B) := by
  have hex : ∀ B, ∃ B' : Option (Fin l), ∃ γ : SL(2, ℤ),
      heckeMatrix l B * g.1 = γ.1 * heckeMatrix l B' := by
    intro B
    have hDet29 : (heckeMatrix l B * g.1).det = l := by
      rw [Matrix.det_mul, g.2, mul_one]
      cases B <;> simp [heckeMatrix, Matrix.det_fin_two_of]
    obtain ⟨δ, B', h⟩ := exists_sl_mul_eq_hecke_matrix hl _ hDet29
    refine ⟨B', δ⁻¹, ?_⟩
    have hδ : (δ⁻¹ : SL(2, ℤ)).1 * δ.1 = 1 := congrArg Subtype.val (inv_mul_cancel δ)
    rw [← h, ← Matrix.mul_assoc, hδ, Matrix.one_mul]
  choose f γ hf using hex
  have hinj : Function.Injective f := by
    intro B₁ B₂ h12
    have hg : g.1 * (g⁻¹ : SL(2, ℤ)).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have hγ : ((γ B₂)⁻¹ : SL(2, ℤ)).1 * (γ B₂).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (γ B₂))
    have k : ∀ B, heckeMatrix l B = (γ B).1 * heckeMatrix l (f B) * (g⁻¹ : SL(2, ℤ)).1 := fun B => by
      rw [← hf, Matrix.mul_assoc, hg, Matrix.mul_one]
    apply hecke_index_eq_of_left_equiv hl (γ B₁ * (γ B₂)⁻¹)
    rw [k B₁, k B₂, h12, show (γ B₁ * (γ B₂)⁻¹).1 = (γ B₁).1 * ((γ B₂)⁻¹ : SL(2, ℤ)).1 from rfl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((γ B₂)⁻¹ : SL(2, ℤ)).1, hγ, Matrix.one_mul]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun B => ⟨γ B, hf B⟩⟩

end ArithmeticResults
