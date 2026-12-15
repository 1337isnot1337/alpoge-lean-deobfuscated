/- Reading edition
Uses weight defect comparisons and Coxeter power translations to construct an invariant
order kernel on adapted elements fixed by the vertex retraction.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order

local notation "δ" => subsetWord Finset.univ

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem weight_one_eq_zero (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem cocycle_swap_neg (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    weightDefect W h g = -weightDefect W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold weightDefect
  omega

private theorem cocycle_self_eq_zero (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : weightDefect W g g = 0 := by
  unfold weightDefect
  rw [inv_mul_cancel, weight_one_eq_zero hinv]
  ring

private theorem cocycle_translate_identity (g h k : Γ) :
    weightDefect W g h + weightDefect W h k - weightDefect W g k = weightDefect W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold weightDefect
  rw [e]
  ring

private theorem cocycle_inv_translate (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    weightDefect W a⁻¹ (a⁻¹ * b) = -weightDefect W a b := by
  unfold weightDefect
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem weightDefect_total {e : Γ} (hC : CofinalWeight W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : weightDefect W a b = 1 ∨ weightDefect W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [cocycle_swap_neg hC.inv]
    omega

private theorem weightDefect_trans3 {e : Γ} (hC : CofinalWeight W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : weightDefect W a b = 1) (hbc : weightDefect W b c = 1) : weightDefect W a c = 1 := by
  have hcyc := cocycle_translate_identity (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [cocycle_swap_neg hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [cocycle_self_eq_zero hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [cocycle_self_eq_zero hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have hUnit := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

private theorem walkEndpoint_mul (hW : wordActionLaws) (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem lift_mul3 (hW : wordActionLaws) (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem walkEndpoint_one (hW : wordActionLaws) (v : V) : walkEndpoint ε v 1 = v := (hW d V ε v).2.1

private theorem lift_one2 (hW : wordActionLaws) (v : V) : exists_conjugating ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem act_retract_eq_act (hW : wordActionLaws) (v : V) (g : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε v (exists_conjugating ε v g) = walkEndpoint ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem lift_idem2 (hW : wordActionLaws) (v : V) (g : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (exists_conjugating ε v g) = exists_conjugating ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem mem_parabolic_univ (g : Order.InvolutionGroup (d + 2)) : g ∈ sub2 Finset.univ := by
  unfold sub2
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.InvolutionGroup (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.InvolutionGroup (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem act_act_inv (hW : wordActionLaws) (u : V) (g : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε (walkEndpoint ε u g) g⁻¹ = u := by
  rw [← walkEndpoint_mul hW, mul_inv_cancel, walkEndpoint_one hW]

private theorem retract_act_inv (hW : wordActionLaws) (u : V) (g : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε (walkEndpoint ε u g) g⁻¹ = (exists_conjugating ε u g)⁻¹ := by
  have h := lift_mul3 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, lift_one2 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem lift_lift_mul (hW : wordActionLaws) (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (exists_conjugating ε v g * h) = exists_conjugating ε v (g * h) := by
  rw [lift_mul3 hW, lift_mul3 hW v g, act_retract_eq_act hW, lift_idem2 hW]

private theorem lift_mul_of_fixed (hW : wordActionLaws) {v : V} {g : Order.InvolutionGroup (d + 2)}
    (hg : walkEndpoint ε v g = v) (h : Order.InvolutionGroup (d + 2)) : exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε v h := by
  rw [lift_mul3 hW, hg]

private theorem lift_mul_lift_mul (hW : wordActionLaws) {v : V} {x : Order.InvolutionGroup (d + 2)}
    (hx : walkEndpoint ε v x = v) (y z : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (x * exists_conjugating ε v y * z) = exists_conjugating ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, lift_mul_of_fixed hW hx, lift_mul_of_fixed hW hx, lift_lift_mul hW]

private theorem lift_cancel_right (hW : wordActionLaws) {v : V} {x y g : Order.InvolutionGroup (d + 2)}
    (h : exists_conjugating ε v (x * g) = exists_conjugating ε v (y * g)) : exists_conjugating ε v x = exists_conjugating ε v y := by
  have h1 : walkEndpoint ε (walkEndpoint ε v x) g = walkEndpoint ε (walkEndpoint ε v y) g := by
    rw [← walkEndpoint_mul hW, ← walkEndpoint_mul hW, ← act_retract_eq_act hW v (x * g), h, act_retract_eq_act hW]
  have hd : walkEndpoint ε v x = walkEndpoint ε v y :=
    calc walkEndpoint ε v x = walkEndpoint ε (walkEndpoint ε (walkEndpoint ε v x) g) g⁻¹ := (act_act_inv hW _ g).symm
      _ = walkEndpoint ε (walkEndpoint ε (walkEndpoint ε v y) g) g⁻¹ := by rw [h1]
      _ = walkEndpoint ε v y := act_act_inv hW _ g
  rw [lift_mul3 hW, lift_mul3 hW, hd] at h
  exact mul_right_cancel h

private theorem notInPowerOrbit_lift_iff (hW : wordActionLaws) {v : V} {g : Order.InvolutionGroup (d + 2)} :
    NotInPowerOrbit ε .univ v (exists_conjugating ε v g) ↔ NotInPowerOrbit ε .univ v g := by
  simp only [NotInPowerOrbit, lift_idem2 hW]

private theorem notInPowerOrbit_mul_coxeter (hW : wordActionLaws) {v : V} {x : Order.InvolutionGroup (d + 2)}
    (hx : NotInPowerOrbit ε .univ v x) (m : ℤ) : NotInPowerOrbit ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply lift_cancel_right hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem notInPowerOrbit_coxeter_mul (hW : wordActionLaws) {v : V} {x : Order.InvolutionGroup (d + 2)}
    (hx : NotInPowerOrbit ε .univ v x) {m : ℤ} (hm : walkEndpoint ε v (δ ^ m) = v) : NotInPowerOrbit ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : exists_conjugating ε v (δ ^ n) = exists_conjugating ε v (δ ^ m) * exists_conjugating ε v (δ ^ (n - m)) := by
    rw [← lift_mul_of_fixed hW hm, ← zpow_add]
    congr 2
    omega
  rw [lift_mul_of_fixed hW hm, e] at hn
  exact mul_left_cancel hn

private theorem walkEndpoint_zpow_of_forall_fixed (hW : wordActionLaws) {g : Order.InvolutionGroup (d + 2)}
    (hg : ∀ u : V, walkEndpoint ε u g = u) (m : ℤ) (u : V) : walkEndpoint ε u (g ^ m) = u := by
  have hSquareInv : walkEndpoint ε u g⁻¹ = u := by
    have h := act_act_inv hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, walkEndpoint_one hW]
  | succ n ih => rw [zpow_add_one, walkEndpoint_mul hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, walkEndpoint_mul hW, ih, hSquareInv]

private theorem walkEndpoint_coxeter_pow_card2 (hW : wordActionLaws) (hR : isTransitiveLoopless ε) (u : V) :
    walkEndpoint ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => walkEndpoint ε w δ
      invFun := fun w => walkEndpoint ε w δ⁻¹
      left_inv := fun w => act_act_inv hW w _
      right_inv := fun w => by simpa using act_act_inv hW (ε := ε) w δ⁻¹ }
  have hSquarePow : ∀ (n : ℕ) (w : V), walkEndpoint ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, walkEndpoint_one hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.InvolutionGroup (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, walkEndpoint_mul hW, ih, Equiv.Perm.mul_apply]
      rfl
  have hOrbitUniv : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR.2 u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, hSquarePow]; rfl⟩
  have hOrbitCard : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq hOrbitUniv).trans (Equiv.Set.univ V))
  have hMinPeriod : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, hOrbitCard]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [hMinPeriod])
  rw [hSquarePow]
  exact h

private theorem defect_right_pos_zpow_eq_one (hImportedChain : OrbitWeightDichotomy) {u : V} {h : Order.InvolutionGroup (d + 2)}
    (hh : NotInPowerOrbit ε .univ u h) {m : ℤ} (hm : 0 < m) :
    weightDefect reducedWordWeight (exists_conjugating ε u h) (exists_conjugating ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((hImportedChain d V ε Finset.univ u).2 h (mem_parabolic_univ h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem eventually_left_pow_defect_eq_one (hImportedChain : OrbitWeightDichotomy) {u : V} {h : Order.InvolutionGroup (d + 2)}
    (hh : NotInPowerOrbit ε .univ u h) (g : Order.InvolutionGroup (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, weightDefect reducedWordWeight (exists_conjugating ε u (δ ^ n * g)) (exists_conjugating ε u h) = 1 :=
  ((hImportedChain d V ε Finset.univ u).2 h (mem_parabolic_univ h) hh).2.2.2.1 g

private theorem defect_left_zpow_transport (hImportedChain : OrbitWeightDichotomy) {u : V} {g h : Order.InvolutionGroup (d + 2)}
    (hg : NotInPowerOrbit ε .univ u g) (hh : NotInPowerOrbit ε .univ u h) (n : ℤ) {w : V} (hw : walkEndpoint ε w (δ ^ n) = u) :
    weightDefect reducedWordWeight (exists_conjugating ε w (δ ^ n * g)) (exists_conjugating ε w (δ ^ n * h)) =
      weightDefect reducedWordWeight (exists_conjugating ε u g) (exists_conjugating ε u h) :=
  ((hImportedChain d V ε Finset.univ u).2 h (mem_parabolic_univ h) hh).2.2.2.2 g (mem_parabolic_univ g) hg n w hw

private theorem weightDefect_coxeter_shift (hW : wordActionLaws) (hImportedChain : OrbitWeightDichotomy)
    (hinv : ∀ g : Order.InvolutionGroup (d + 2), reducedWordWeight g⁻¹ = -reducedWordWeight g) {k : ℤ}
    (hk : ∀ u : V, walkEndpoint ε u (δ ^ k) = u) {v : V} {a b : Order.InvolutionGroup (d + 2)}
    (ha : exists_conjugating ε v a = a) (hao : NotInPowerOrbit ε .univ v a) (hb : exists_conjugating ε v b = b)
    (hab : ∀ m : ℤ, b ≠ exists_conjugating ε v (a * δ ^ m)) :
    weightDefect reducedWordWeight (exists_conjugating ε v (a * δ ^ k)) b = weightDefect reducedWordWeight a b := by
  obtain ⟨w, hw⟩ : ∃ w, walkEndpoint ε v a = w := ⟨_, rfl⟩
  have hk' : walkEndpoint ε w (δ ^ (-k)) = w := by
    have h := act_act_inv hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : exists_conjugating ε w (δ ^ (-k)) = (exists_conjugating ε w (δ ^ k))⁻¹ := by
    have h := retract_act_inv hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hWirtingerInv : exists_conjugating ε w a⁻¹ = a⁻¹ := by rw [← hw, retract_act_inv hW, ha]
  have hSquareInvEq : walkEndpoint ε w a⁻¹ = v := by rw [← hw, act_act_inv hW]
  have hab' : exists_conjugating ε w (a⁻¹ * b) = a⁻¹ * b := by rw [lift_mul3 hW, hWirtingerInv, hSquareInvEq, hb]
  have e1 : (exists_conjugating ε v (a * δ ^ k))⁻¹ = exists_conjugating ε w (δ ^ (-k) * a⁻¹) := by
    rw [lift_mul_of_fixed hW hk', hneg, hWirtingerInv, lift_mul3 hW, ha, hw, mul_inv_rev]
  have e2 : (exists_conjugating ε v (a * δ ^ k))⁻¹ * b = exists_conjugating ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, lift_mul_of_fixed hW hk', lift_mul_of_fixed hW hk', hWirtingerInv, hab', mul_assoc]
  have hAdaptedInv : NotInPowerOrbit ε .univ w a⁻¹ := by
    intro n hn
    rw [hWirtingerInv] at hn
    have hd : walkEndpoint ε w (δ ^ n) = v := by rw [← act_retract_eq_act hW w (δ ^ n), ← hn, hSquareInvEq]
    have h2 := retract_act_inv hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have hAdaptedMul : NotInPowerOrbit ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [lift_mul3 hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := defect_left_zpow_transport hImportedChain hAdaptedInv hAdaptedMul (-k) hk'
  rw [hWirtingerInv, hab', cocycle_inv_translate hinv] at step
  have h3 := cocycle_inv_translate hinv (exists_conjugating ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem weightDefect_coxeter_shift_eq_one (hW : wordActionLaws) (hImportedChain : OrbitWeightDichotomy) {e : Order.InvolutionGroup (d + 2)}
    (hC : CofinalWeight reducedWordWeight e) {k : ℤ} (hk : ∀ u : V, walkEndpoint ε u (δ ^ k) = u)
    {v : V} {a b : Order.InvolutionGroup (d + 2)} (ha : exists_conjugating ε v a = a) (hao : NotInPowerOrbit ε .univ v a)
    (hb : exists_conjugating ε v b = b) (hbo : NotInPowerOrbit ε .univ v b) (hab : weightDefect reducedWordWeight a b = 1) :
    weightDefect reducedWordWeight (exists_conjugating ε v (a * δ ^ k)) (exists_conjugating ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = exists_conjugating ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = exists_conjugating ε v (b * δ ^ (-m)) := by
          rw [hm, lift_lift_mul hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := defect_right_pos_zpow_eq_one hImportedChain hbo (neg_pos.mpr h)
        rw [hb, ← hba, cocycle_swap_neg hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [cocycle_self_eq_zero hC.inv] at hab
        omega
      · exact h
    have h4 := defect_right_pos_zpow_eq_one hImportedChain (notInPowerOrbit_mul_coxeter hW hao k) hm0
    have e : exists_conjugating ε v (a * δ ^ k * δ ^ m) = exists_conjugating ε v (b * δ ^ k) := by
      rw [hm, lift_lift_mul hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, exists_conjugating ε v (b * δ ^ k) ≠ exists_conjugating ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply lift_cancel_right hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ exists_conjugating ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, lift_lift_mul hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [weightDefect_coxeter_shift hW hImportedChain hC.inv hk ha hao (lift_idem2 hW v _) h1,
      cocycle_swap_neg hC.inv, weightDefect_coxeter_shift hW hImportedChain hC.inv hk hb hbo ha h2,
      cocycle_swap_neg hC.inv, neg_neg, hab]

end Walks

private abbrev FixedLift2 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.InvolutionGroup (d + 2) // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t}

theorem invariant_kernel_of_chain : chainImpliesInvariantKernel := by
  intro hInitial hSecond hW hWExtra hImportedChain d V _ _ ε v hR
  classical
  have hC : CofinalWeight (reducedWordWeight (d := d + 2)) δ := hSecond d
  obtain ⟨k, hCardEq⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), walkEndpoint ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← hCardEq, zpow_mul, zpow_natCast]
    exact walkEndpoint_zpow_of_forall_fixed hW (walkEndpoint_coxeter_pow_card2 hW hR) m u
  have hk : ∀ u : V, walkEndpoint ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, walkEndpoint ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have hkPos : 0 < k := by
    rw [← hCardEq]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hNeOne : ∀ t : FixedLift2 ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have hStrictOrder : IsStrictTotalOrder (FixedLift2 ε v) (fun a b => weightDefect reducedWordWeight a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases weightDefect_total hC (hNeOne a) (hNeOne b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [cocycle_self_eq_zero hC.inv] at h
        omega
      trans := fun a b c hab hbc => weightDefect_trans3 hC (hNeOne a) (hNeOne c) hab hbc }
  let _ : LinearOrder (FixedLift2 ε v) :=
    linearOrderOfSTO (fun a b : FixedLift2 ε v => weightDefect reducedWordWeight a.1 b.1 = 1)
  have hlt : ∀ a b : FixedLift2 ε v, a < b ↔ weightDefect reducedWordWeight a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have hConjAdapted : ∀ t : FixedLift2 ε v, NotInPowerOrbit ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact notInPowerOrbit_coxeter_mul hW (notInPowerOrbit_mul_coxeter hW t.2.2 k) (hk' v)
  let conjMap : FixedLift2 ε v → FixedLift2 ε v := fun t =>
    ⟨exists_conjugating ε v (δ ^ (-k) * t.1 * δ ^ k), lift_idem2 hW _ _, (notInPowerOrbit_lift_iff hW).mpr (hConjAdapted t)⟩
  have hConjMapVal : ∀ t, (conjMap t).1 = exists_conjugating ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : FixedLift2 ε v,
      exists_conjugating ε v (δ ^ (-k) * t.1 * δ ^ k) = exists_conjugating ε v (δ ^ (-k) * exists_conjugating ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, lift_mul_of_fixed hW (hk' v), lift_mul_of_fixed hW (hk' v), lift_idem2 hW]
  have hStrictMono : StrictMono conjMap := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [hConjMapVal, hConjMapVal, hsplit, hsplit, defect_left_zpow_transport hImportedChain ((notInPowerOrbit_lift_iff hW).mpr (notInPowerOrbit_mul_coxeter hW a.2.2 k))
      ((notInPowerOrbit_lift_iff hW).mpr (notInPowerOrbit_mul_coxeter hW b.2.2 k)) (-k) (hk' v), lift_idem2 hW, lift_idem2 hW]
    exact weightDefect_coxeter_shift_eq_one hW hImportedChain hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have hSurjective : Function.Surjective conjMap := by
    intro t
    have hoff : NotInPowerOrbit ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact notInPowerOrbit_coxeter_mul hW (notInPowerOrbit_mul_coxeter hW t.2.2 (-k)) (hk v)
    refine ⟨⟨exists_conjugating ε v (δ ^ k * t.1 * δ ^ (-k)), lift_idem2 hW _ _, (notInPowerOrbit_lift_iff hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show exists_conjugating ε v (δ ^ (-k) * exists_conjugating ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [lift_mul_lift_mul hW (hk' v)]
    have e : (δ : Order.InvolutionGroup (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have hIterateVal : ∀ (n : ℕ) (t : FixedLift2 ε v),
      (conjMap^[n] t).1 = exists_conjugating ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', hConjMapVal, ih, lift_mul_lift_mul hW (hk' v)]
      congr 1
      push_cast
      group
  have hIterateUnbounded : ∀ s t : FixedLift2 ε v, ∃ n : ℕ, t < conjMap^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventually_left_pow_defect_eq_one hImportedChain s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : walkEndpoint ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : walkEndpoint ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have hConjAdaptedInv : NotInPowerOrbit ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact notInPowerOrbit_coxeter_mul hW (notInPowerOrbit_mul_coxeter hW t.2.2 _) hp
    let t₀ : FixedLift2 ε v := ⟨exists_conjugating ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      lift_idem2 hW _ _, (notInPowerOrbit_lift_iff hW).mpr hConjAdaptedInv⟩
    let a : FixedLift2 ε v := ⟨exists_conjugating ε v (δ ^ (k * (n : ℤ)) * t.1), lift_idem2 hW _ _,
      (notInPowerOrbit_lift_iff hW).mpr (notInPowerOrbit_coxeter_mul hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos hkPos (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := defect_right_pos_zpow_eq_one hImportedChain ((notInPowerOrbit_lift_iff hW).mpr hConjAdaptedInv) hpos
      rw [lift_idem2 hW, lift_lift_mul hW] at h4
      have e : exists_conjugating ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          exists_conjugating ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.InvolutionGroup (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← hCardEq, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show weightDefect reducedWordWeight (exists_conjugating ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : conjMap^[n] t₀ = t := by
      apply Subtype.ext
      rw [hIterateVal]
      show exists_conjugating ε v (δ ^ (k * -(n : ℤ)) * exists_conjugating ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [lift_mul_lift_mul hW hq]
      have e : (δ : Order.InvolutionGroup (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (hStrictMono.iterate n) (h1.trans h2)
  let conjOrderIso : FixedLift2 ε v ≃o FixedLift2 ε v := StrictMono.orderIsoOfSurjective conjMap hStrictMono hSurjective
  obtain ⟨c, hc, hcz, hcg⟩ := hInitial (FixedLift2 ε v) conjOrderIso hIterateUnbounded
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = conjOrderIso t := by
      apply Subtype.ext
      rw [ht]
      show _ = exists_conjugating ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← hCardEq, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have hPhiProp := (hWExtra d V ε).2.1 φ ε hφ
    have hPhiAdapted : ∀ u : FixedLift2 ε v, NotInPowerOrbit ε .univ v (exists_conjugating ε v (φ u.1)) := fun u =>
      (notInPowerOrbit_lift_iff hW).mpr ((hPhiProp.2.2 v u.1).2.mpr u.2.2)
    let f : FixedLift2 ε v → FixedLift2 ε v := fun u => ⟨exists_conjugating ε v (φ u.1), lift_idem2 hW _ _, hPhiAdapted u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show weightDefect reducedWordWeight (exists_conjugating ε v (φ a.1)) (exists_conjugating ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have hPhiFixesPow : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (conjOrderIso u) = conjOrderIso (f u) := by
      intro u
      apply Subtype.ext
      show exists_conjugating ε v (φ (exists_conjugating ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        exists_conjugating ε v (δ ^ (-k) * exists_conjugating ε v (φ u.1) * δ ^ k)
      rw [lift_mul_lift_mul hW (hk' v),
        ((hPhiProp.2.2 v (exists_conjugating ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (lift_idem2 hW _ _), map_mul, map_mul, hPhiFixesPow, hPhiFixesPow]
    have hsEq : s' = f s := Subtype.ext hs
    have htEq : t' = f t := Subtype.ext ht
    rw [hsEq, htEq]
    exact hcg f hf hfz s t

end ArithmeticCore.MilnorWood2.Monodromy
