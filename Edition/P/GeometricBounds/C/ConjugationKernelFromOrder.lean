/- Reading edition
Shows the weight defect of a cofinal weight defines a strict total order on elements
outside the cyclic subgroup of δ, invariant under δ-conjugation, yielding a conjugation
kernel.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

namespace ArithmeticCore.MilnorWood2.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev NonPowerElements (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem weight_one_eq_zero (hC : CofinalWeight W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem weight_defect_swap (hC : CofinalWeight W δ) (g h : Γ) : weightDefect W h g = -weightDefect W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold weightDefect
  omega

private theorem weight_defect_self (hC : CofinalWeight W δ) (g : Γ) : weightDefect W g g = 0 := by
  unfold weightDefect
  rw [inv_mul_cancel, weight_one_eq_zero hC]
  ring

private theorem weight_defect_cocycle (g h k : Γ) :
    weightDefect W g h + weightDefect W h k - weightDefect W g k = weightDefect W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold weightDefect
  rw [e]
  ring

private theorem ne_one_of_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem ne_inv_of_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem weight_conj_eq (hC : CofinalWeight W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
  by_cases h1 : g = 1
  · subst h1; simp
  by_cases h2 : g = δ⁻¹
  · subst h2; simp
  have ha := hC.least (g * δ) (fun h => h2 (eq_inv_of_mul_eq_one_left h))
    (fun h => h1 (by simpa using h))
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold weightDefect at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem defect_conj_eq (hC : CofinalWeight W δ) (g h : Γ) :
    weightDefect W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = weightDefect W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold weightDefect
  rw [e, weight_conj_eq hC, weight_conj_eq hC, weight_conj_eq hC]

private theorem defect_mul_delta_eq_one (hC : CofinalWeight W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    weightDefect W g (g * δ) = 1 := by
  have h1 := ne_one_of_not_mem_zpowers hg
  have h2 := ne_inv_of_not_mem_zpowers hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold weightDefect at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem conj_inv_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem conj_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem pow_mul_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem mul_inv_pow_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem defect_strict_total_order (hC : CofinalWeight W δ) :
    IsStrictTotalOrder (NonPowerElements δ) (fun a b => weightDefect W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra hNonzero
    rcases hC.unit a.1 b.1 (ne_one_of_not_mem_zpowers a.2) (ne_one_of_not_mem_zpowers b.2)
      (fun h => hNonzero (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [weight_defect_swap hC, h]; rfl)
  irrefl a := by
    simp [weight_defect_self hC]
  trans a b e hab hbe := by
    have hcyc := weight_defect_cocycle (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, weight_defect_swap hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, weight_defect_self hC] at hab
      omega
    have hbNeE : b.1 ≠ e.1 := by
      intro h
      rw [← h, weight_defect_self hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => hbNeE (mul_left_cancel h))
    have hUnit := hC.unit a.1 e.1 (ne_one_of_not_mem_zpowers a.2) (ne_one_of_not_mem_zpowers e.2) hae
    omega

theorem conjugation_kernel_from_order : ConjugationKernelFromOrder := by
  intro baseGroup Γ _ W δ hC
  classical
  have := defect_strict_total_order hC
  let _ : LinearOrder (NonPowerElements δ) := linearOrderOfSTO (fun a b => weightDefect W a.1 b.1 = 1)
  have hlt : ∀ a b : NonPowerElements δ, a < b ↔ weightDefect W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : NonPowerElements δ → NonPowerElements δ := fun t => ⟨δ⁻¹ * t.1 * δ, conj_inv_not_mem_zpowers t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (defect_conj_eq hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, conj_not_mem_zpowers t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : NonPowerElements δ ≃o NonPowerElements δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have hzConj : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have hzIterConj : ∀ (n : ℕ) (t : NonPowerElements δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', hzConj, ih, pow_succ]
      group
  have hShiftLe : ∀ (x : NonPowerElements δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, mul_inv_pow_not_mem_zpowers x.2 n⟩ : NonPowerElements δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show weightDefect W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact defect_mul_delta_eq_one hC (mul_inv_pow_not_mem_zpowers x.2 (n + 1))
  have hUnbounded : ∀ s t : NonPowerElements δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.normalBranch t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : NonPowerElements δ := ⟨δ ^ n * t.1, pow_mul_not_mem_zpowers t.2 n⟩
    let u : NonPowerElements δ := ⟨v.1 * (δ ^ n)⁻¹, mul_inv_pow_not_mem_zpowers v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (hShiftLe v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [hzIterConj]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := baseGroup (NonPowerElements δ) z hUnbounded
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [hzConj, ht])
    rw [e, hcz]
  · intro φ hPhiProp hPhiAux s t s' t' hs ht
    have hmem : ∀ u : NonPowerElements δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, hPhiProp, hk])⟩)
    let f : NonPowerElements δ → NonPowerElements δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show weightDefect W (φ a.1) (φ b.1) = 1
      unfold weightDefect at h ⊢
      rw [← map_inv, ← map_mul, hPhiAux, hPhiAux, hPhiAux]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, hPhiProp]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end ArithmeticCore.MilnorWood2.Order
