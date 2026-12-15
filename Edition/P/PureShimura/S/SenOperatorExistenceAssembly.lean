/- Reading edition
Inverts matrices close to the identity and combines decomposition, descent and
approximation inputs to prove the step producing bounded Sen operators for small
representations.
-/

import P.PureShimura.S.SenOperatorNaturalityProof

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2.X
open Matrix Filter Topology
theorem inv2 {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (hRNonneg5 : 0 ≤ r) (r1 : r < 1) (h : EntriesBoundedBy2 r (B - 1)) : ∃ B', B * B' = 1 ∧ EntriesBoundedBy2 1 B' := by
  have h' : EntriesBoundedBy2 r (1 - B) := by simpa using entriesBounded_neg h
  have hPlaneNormPow : ∀ n : ℕ, EntriesBoundedBy2 (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using entriesBounded_one
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) hRNonneg5 ih h'
  obtain ⟨L, t⟩ := ultralimitFiltration (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact hPlaneNormPow n
  refine ⟨L, (sub_eq_zero.1 (eq_zero_of_forall_entries_bounded fun ε e => mono (bound_of_tendsto ((t.const_mul B).const_sub 1) (interp (C := 1) hRNonneg5 r1)
    (.of_forall fun n => ?_)) e.le)).symm, bound_of_tendsto t tendsto_const_nhds (.of_forall fun n => sum2 _ _ zero_le_one fun i _ =>
      mono (hPlaneNormPow i) (by simpa using pow_le_one₀ hRNonneg5 r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact hPlaneNormPow n
theorem exists_solution : LiftStepFromInputs := by
  intro exists_larger_level HH HD deep2 p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := exists_larger_level p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, hGammaSpec⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have hGammaFromLevel := l' hγ
  have nN := (T.normal_of_mem N hN).1
  have hInfKerConjMem : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := inv_prime_pos (p := p)
  have hPrimeAux := inv_prime_lt_one (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le hPrimeAux n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.IsTrivialOn (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (hInfKerConjMem γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have hInvPowMulCube : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have hInvPowMulP : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, hBOneNearIdentity, hBOneSpec⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (hInvPowMulP ▸ ql 18) hr
  rw [hInvPowMulP] at hBOneNearIdentity
  have spliceComm : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [map_action_mul, map_action_up, map_action_map_action, hm.2 g hg g' hg', up_mul, Matrix.mul_assoc]
  have hConjugationBound : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → EntriesBoundedBy2 1 B → EntriesBoundedBy2 1 B' → EntriesBoundedBy2 ε (ρ g - 1) →
      EntriesBoundedBy2 ε (B.map (S.a g) - B) → EntriesBoundedBy2 ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := bound_one_mul e y (add (bound_mul_one e (entriesBounded_up S u) (bound_map_action T g x)) v)
    rwa [up_sub, up_one, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', one_le_I_two, hBOneInvNorm⟩ := inv2 (by positivity) (ql 18) hBOneNearIdentity
  have hTwistedEntriesMem : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [hBOneSpec g hg, mul_eq_one_comm.1 one_le_I_two, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_action_mul, one_le_I_two, one_map_action, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [map_action_mul, a, Matrix.mul_assoc, ← spliceComm B₁ g hg.1 γ hGammaFromLevel, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        spliceComm B₁ γ hGammaFromLevel _ (hInfKerConjMem γ g hg).1, hBOneSpec _ (hInfKerConjMem γ g hg)]
    exact congrFun (congrFun this i) j
  have hTwistedNearIdentity : EntriesBoundedBy2 ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    hConjugationBound _ _ _ _ (by positivity) one_le_I_two (controlled_approx_of_same_point (ql 18).le hBOneNearIdentity) hBOneInvNorm (mono (hr γ hGammaFromLevel) (pow_le_pow_of_le_one q0.le hPrimeAux.le (by norm_num))) (by
      have := sub2 (bound_map_action T γ hBOneNearIdentity) hBOneNearIdentity
      rwa [sub_map_action, one_map_action, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, hBTwoUSpec⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt hInvPowMulCube (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, hTwistedEntriesMem i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, hTwistedEntriesMem i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (hTwistedNearIdentity i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have hBTwoNearIdentity : EntriesBoundedBy2 ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have hUNearIdentity : EntriesBoundedBy2 ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have hMatrixProdEq : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) hBTwoUSpec
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have hBTwoFixed : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', hDMulInv, hDInvNorm⟩ := inv2 (by positivity) (ql 13) hBTwoNearIdentity
  have hBOneMulDNorm : EntriesBoundedBy2 1 (B₁ * D) := bound_one_mul zero_le_one (controlled_approx_of_same_point (ql 18).le hBOneNearIdentity) (controlled_approx_of_same_point (ql 13).le hBTwoNearIdentity)
  have hDInvMulBInvNorm : EntriesBoundedBy2 1 (D' * B₁') := bound_one_mul zero_le_one hDInvNorm hBOneInvNorm
  have hProductMulInv : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDMulInv, Matrix.one_mul, one_le_I_two]
  have hProductFixed : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [map_action_mul, hBTwoFixed g hg, ← Matrix.mul_assoc, hBOneSpec g hg]
  have hGammaProduct : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← hMatrixProdEq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, one_le_I_two, Matrix.one_mul, map_action_mul, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 hProductMulInv
  have hUPowFixed : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, one_map_action]
    | succ k ih => rw [pow_succ, map_action_mul, ih, fU g hg l]
  have hGammaPowAndNorm : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ EntriesBoundedBy2 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, up_one, map_action_one, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, entriesBounded_one⟩
    | succ k ih =>
      rw [pow_succ', spliceComm B γ hGammaFromLevel _ (N.pow_mem hGammaFromLevel k), ih.1, map_action_mul, hUPowFixed γ hGammaFromLevel le_rfl, ← Matrix.mul_assoc, hGammaProduct, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, bound_one_mul zero_le_one (controlled_approx_of_same_point (ql 13).le hUNearIdentity) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, hThetaSpec⟩ := deep2 p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono hUNearIdentity (by simpa using pow_le_pow_of_le_one q0.le hPrimeAux.le (by norm_num : 1 ≤ 14))) (hGammaSpec.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, EntriesBoundedBy2 ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨smallLevel, ha, ha'⟩ := hc ε e
    obtain ⟨refinedLevel, hb, hb'⟩ := (T.normal_of_mem N hN).2.2.1 smallLevel ha
    obtain ⟨M, hM, hM1, hM2⟩ := exists_open_subgroup_entries_close T B e hb
    obtain ⟨η, hEtaPos, hη⟩ := (T.normal_of_mem M hM).2.2.2
    obtain ⟨k, hk⟩ := hThetaSpec _ (min ε η) l (lt_min e hEtaPos)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have hbAux6 := (hb' (hM1 h1)).1
    have hGammaPowMem := N.pow_mem hGammaFromLevel k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem hGammaPowMem) hg) (N.inv_mem hbAux6), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := hConjugationBound B B' g₁ ε e.le hProductMulInv hBOneMulDNorm hDInvMulBInvNorm (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, hProductMulInv, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := bound_one_mul e.le (hGammaPowAndNorm k).2 (bound_map_action T (γ ^ k) (bound_map_action T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, spliceComm B _ hGammaPowMem _ (N.mul_mem hh.1 hbAux6), spliceComm B _ hh.1 _ hbAux6, y, map_action_mul S h, ← Matrix.mul_assoc _ (B.map _), hProductFixed h hh, map_action_mul,
      ← Matrix.mul_assoc _ (B.map _), (hGammaPowAndNorm k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [sub_map_action, sub_map_action, one_map_action, one_map_action, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨auxLevel, hc', lc⟩ := T.ratIndicator _ z0
  obtain ⟨M, hM, hMLeN⟩ := (T.normal_of_mem N hN).2.2.1 auxLevel hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, hProductMulInv, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    bound_mul_one (by positivity) (bound_one_mul (by positivity) hBOneMulDNorm t1) hDInvMulBInvNorm⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (eq_zero_of_forall_entries_bounded fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (hMLeN hg).1 (lc g (hMLeN hg).2) ε e
    have := sub2 (bound_map_action T k a) a
    rwa [sub_map_action, hUPowFixed k (hMLeN hk).1 (lc k (hMLeN hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hProductMulInv, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine bound_mul_one (by positivity) (bound_one_mul (by positivity) hBOneMulDNorm ?_) hDInvMulBInvNorm
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [hProductFixed g ⟨(hMLeN hg).1, this⟩, iB', z']
      simpa using entriesBounded_zero (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (hMLeN hg).1 (lc g (hMLeN hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have hZNormLeOne := (norm_z_add_one_eq_one S g).2
    have one_le_I_two : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (norm_z_add_one_eq_one S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ one_le_I_two)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (entriesBounded_smul b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_I_two two_ne_zero) (by positivity)))
    convert this using 1
    simp only [GaloisBanachAlgebraData.z, sub_smul]; abel
end PureShimura2.MainAssembly2.X
