/- Reading edition
Combines lattice kernel estimates and integral imaginary pairings to establish equality of
Hermitian forms under compatibility and subgroup density hypotheses. The lemma
`embed2` is the lattice kernel and saturation statement, and `int` is integrality of
the imaginary part of the pairing on lattice points. The name `remaining_condition`
is both a function and a structure field here. The field `localShiftPoint` in
`reduction_main` carries lattice discreteness data, not a shift point.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.HermitianFormRigidity
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Matrix Module Submodule
theorem exists_scaled_inner_inverse {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : ∃ n ≠ (0 : ℕ), ∃ S : Matrix ι ι ℤ, M * S * M = n • M := by
  obtain ⟨f, hf⟩ : ∃ f, f = toLin' (M.map (Int.castRingHom ℚ)) := ⟨_, rfl⟩
  obtain ⟨r, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l, e'⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (ker_subtype _)
  have k : f ∘ₗ (r ∘ₗ l) ∘ₗ f = f := LinearMap.ext fun x =>
    (congrArg (fun y => f (r y)) (LinearMap.congr_fun e' (f.rangeRestrict x))).trans (congrArg Subtype.val (LinearMap.congr_fun e (f.rangeRestrict x)))
  generalize r ∘ₗ l = s at k
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι => LinearMap.toMatrix' s p.1 p.2
  choose S h using h
  refine ⟨b.1.natAbs * b.1.natAbs, by simp, b.1 • of fun i j => S (i, j), map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  have := congrArg LinearMap.toMatrix' k
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_toLin', ← Matrix.mul_assoc] at this
  show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [_root_.map_mul, _root_.map_mul, map_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix (of fun i j => S (i, j)) = b.1 • LinearMap.toMatrix' s from ext fun i j => h (i, j),
    smul_smul, mul_smul_comm, smul_mul_assoc, RingHom.mapMatrix_apply, this, ← natCast_zsmul, Int.natAbs_mul_self]
theorem embed2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (T : E →ₗ[ℝ] E) (h : ∀ l ∈ L, T l ∈ L) :
    (∀ v, T v = 0 → v ∈ span ℝ {l | T l = 0 ∧ l ∈ L}) ∧ ∃ n ≠ (0 : ℕ), ∀ v, T v ∈ L → ∃ l ∈ L, T (n • v - l) = 0 := by
  classical
  obtain ⟨ι, _, c, e⟩ : ∃ (ι : Type) (_ : Fintype ι) (c : Basis ι ℝ E), span ℤ (Set.range c) = L :=
    ⟨_, inferInstance, (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L, Basis.ofZLatticeBasis_span ℝ L _⟩
  have m : ∀ i, c i ∈ L := fun i => e.le (subset_span ⟨i, rfl⟩)
  choose M hM using fun j => (mem_span_range_iff_exists_fun ℤ).1 (e.ge (h _ (m j)))
  obtain ⟨n, n0, S, k⟩ := exists_scaled_inner_inverse (of fun i j => M j i)
  obtain ⟨φ, f⟩ : ∃ φ : Matrix ι ι ℤ →+* E →ₗ[ℝ] E, ∀ A j, φ A (c j) = ∑ i, A i j • c i :=
    ⟨(toLinAlgEquiv c).toRingEquiv.toRingHom.comp (Int.castRingHom ℝ).mapMatrix, fun A j =>
      (toLinAlgEquiv_self c (A.map (Int.castRingHom ℝ)) j).trans (Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ (A i j) (c i))⟩
  have a : φ (of fun i j => M j i) = T := c.ext fun j => (f _ j).trans (hM j)
  have s : ∀ l ∈ L, φ S l ∈ L := fun l u => by
    obtain ⟨x, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 (e.ge u)
    simp only [map_sum, map_zsmul, f]
    exact sum_mem fun j _ => L.smul_mem _ (sum_mem fun i _ => L.smul_mem _ (m i))
  have z : ∀ v, T (n • v - φ S (T v)) = 0 := fun v => by
    have := congrArg φ k
    rw [_root_.map_mul, _root_.map_mul, map_nsmul, a] at this
    rw [_root_.map_sub, map_nsmul]
    exact sub_eq_zero.2 (LinearMap.congr_fun this v).symm
  refine ⟨fun v u => (smul_mem_iff _ (Nat.cast_ne_zero.2 n0 : (n : ℝ) ≠ 0)).1 ?_, n, n0, fun v u => ⟨_, s _ u, z v⟩⟩
  have : (n : ℝ) • v = (n • 1 - φ S * T) (∑ i, c.repr v i • c i) := by simp [u, Nat.cast_smul_eq_nsmul]
  rw [this, map_sum]
  exact sum_mem fun i _ => by rw [_root_.map_smul]; exact smul_mem _ _ (subset_span ⟨z _, sub_mem (nsmul_mem (m i) n) (s _ (h _ (m i)))⟩)
variable {g : ℕ} {I G : Type} [AddCommGroup G] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H H' W : Matrix (Fin g) (Fin g) ℂ}
theorem int [Fintype I] {ϑ : (Fin g → ℂ) → I → ℂ} (t : AuxIndex2 Λ H ϑ) (n : ϑ 0 ≠ 0) {l l' : Fin g → ℂ} (a : l ∈ Λ) (b : l' ∈ Λ) : ∃ k : ℤ, (hermitianForm H l l').im = k := by
  obtain ⟨x, x1, p⟩ := t.remaining_condition l a
  obtain ⟨y, hYSpec, q⟩ := t.remaining_condition l' b
  have e := (q (0 + l)).symm.trans ((congrArg ϑ (add_right_comm 0 l l')).trans (p (0 + l')))
  rw [p, q, smul_smul, smul_smul, mul_mul_mul_comm, mul_mul_mul_comm x, mul_comm x, ← Complex.exp_add, ← Complex.exp_add] at e
  obtain ⟨k, e⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [x1, hYSpec])) (smul_left_injective ℂ n e))
  have c : hermitianForm H l' l = starRingEnd ℂ (hermitianForm H l l') := by
    rw [hermitianForm, hermitianForm, starRingEnd_apply, star_dotProduct, star_mulVec, t.hHerm2.eq, dotProduct_mulVec]
  have z : ∀ l, hermitianForm H 0 l = 0 := fun l => by simp [hermitianForm]
  rw [zero_add, zero_add, c, z, z] at e
  have := congrArg Complex.im e
  simp at this
  exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
theorem exists_lattice_map_mul_eq_sixteen_smul (la : ∀ a, remaining_condition W a ∈ Λ ↔ a ∈ standardLattice2 g) (hImSym : ∀ a b, (hermitianForm H (remaining_condition W a) (remaining_condition W b)).im = 16 * sym a b) (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ k : ℤ, (hermitianForm H' l l').im = k) :
    ∃ A : Matrix (Fin g) (Fin g) ℂ, H * A = 16 • H' ∧ ∀ l ∈ Λ, A *ᵥ l ∈ Λ := by
  let P : V (Fin g) →ₗ[ℝ] Fin g → ℂ := ⟨⟨remaining_condition W, fun a b => funext fun i => by simp [remaining_condition, hcLe2, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]; ring⟩,
    fun c a => funext fun i => by simp [remaining_condition, hcLe2, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]⟩
  have s : ∀ (a : V (Fin g)) i, sym a (localShiftPoint (0, Pi.single i 1)) = a.1 i ∧ sym a (localShiftPoint (Pi.single i (-1), 0)) = a.2 i := fun a i => by
    simp [sym, localShiftPoint, dotProduct, Pi.single_apply]
  have z : ∀ a, H *ᵥ remaining_condition W a = 0 → a = 0 := fun a e => by
    have : ∀ b, sym a b = 0 := fun b => by simpa [hermitianForm, e] using hImSym a b
    exact Prod.ext (funext fun i => (s a i).1.symm.trans (this _)) (funext fun i => (s a i).2.symm.trans (this _))
  have hSurj : Function.Surjective (remaining_condition W) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P) (by simp [finrank_pi_fintype, mul_two])).1
    ((injective_iff_map_eq_zero P).2 fun a e => z a (by rw [show remaining_condition W a = 0 from e, mulVec_zero]))
  have d : IsUnit H.det := isUnit_iff_ne_zero.2 fun e => by
    obtain ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 e
    obtain ⟨a, rfl⟩ := hSurj v
    exact n (by rw [z a e]; exact P.map_zero)
  have e : H * (H⁻¹ * 16 • H') = 16 • H' := mul_nonsing_inv_cancel_left _ _ d
  refine ⟨_, e, fun l m => ?_⟩
  obtain ⟨a, k⟩ := hSurj ((H⁻¹ * 16 • H') *ᵥ l)
  have w : ∀ b, ∃ k : ℤ, sym a (localShiftPoint b) = k := fun b => (h l m _ ((la _).2 (AddSubgroup.subset_closure ⟨b, rfl⟩))).imp fun j v => by
    have := hImSym a (localShiftPoint b)
    rw [k, hermitianForm, mulVec_mulVec, e, smul_mulVec, dotProduct_smul, Complex.im_nsmul, show (star _ ⬝ᵥ H' *ᵥ l).im = j from v, nsmul_eq_mul] at this
    push_cast at this
    linarith
  choose y w using w
  exact k ▸ (la a).2 (AddSubgroup.subset_closure ⟨(fun i => y (0, Pi.single i 1), fun i => y (Pi.single i (-1), 0)),
    Prod.ext (funext fun i => (w _).symm.trans (s a i).1) (funext fun i => (w _).symm.trans (s a i).2)⟩)
theorem reduction_main {R : Matrix (Fin g) (Fin g) ℂ → (G → ℝ) → Prop} {q q' : G → ℝ} {Γ : AddSubgroup G} (hBase : Base Λ u) (h : H.IsHermitian) (h' : H'.IsHermitian)
    (hUnique : ∀ {K a b}, R K a → R K b → a = b) (ad : ∀ {K K' a b}, R K a → R K' b → R (K + K') (a + b)) (r : R H q) (r' : R H' q') (pr : IsNonnegativeQuadratic q)
    (pl : ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∃ f : G →+ G, (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u) ∧ R (Nᴴ * H * N) (q ∘ f))
    (en : ∃ A : Matrix (Fin g) (Fin g) ℂ, H * A = 16 • H' ∧ ∀ l ∈ Λ, A *ᵥ l ∈ Λ)
    (st : ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u) (hZeroFinite : {a ∈ Γ | q a = 0}.Finite) (e : ∀ a ∈ Γ, q' a = q a)
    (hbStep : ∀ (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ), n ≠ 0 → (∀ z ∈ U, z ∈ span ℝ (U ∩ Λ : Set _)) → (∀ a ∈ Γ, ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U) → U = ⊤) : H' = H := by
  obtain ⟨β, k, m⟩ : ∃ β : Matrix (Fin g) (Fin g) ℂ, H * β = 16 • (H' - H) ∧ ∀ l ∈ Λ, β *ᵥ l ∈ Λ := en.elim fun A a =>
    ⟨A - 16 • 1, by rw [mul_sub, a.1, mul_smul_comm, mul_one, smul_sub], fun l v => by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_mem (a.2 l v) (nsmul_mem v _)⟩
  have s : βᴴ * H = H * β := by rw [← h.eq, ← conjTranspose_mul, h.eq, k, conjTranspose_nsmul, (h'.sub h).eq]
  have o : ∀ {z a a'}, (z, a) ∈ u → (z, a') ∈ u → a = a' := fun x y => sub_eq_zero.1 (hBase.ker.2 _ (by simpa using sub_mem x y))
  have hScaleRel : ∀ {K a}, R K a → ∀ n : ℕ, R ((n + 1) • K) ((n + 1) • a) := fun x n => by
    induction n with
    | zero => simpa using x
    | succ n ih => rw [succ_nsmul, succ_nsmul _ (n + 1)]; exact ad ih x
  have p1 : ∀ (N : Matrix (Fin g) (Fin g) ℂ) (f : G → G), (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u) →
      R (Nᴴ * H * N) (q ∘ f) ∧ R ((1 + N)ᴴ * H * (1 + N)) (q ∘ fun a => a + f a) := fun N f v w => by
    obtain ⟨f₁, a, b⟩ := pl N v
    obtain ⟨f₂, c, d⟩ := pl (1 + N) fun l x => by rw [add_mulVec, one_mulVec]; exact add_mem x (v l x)
    rw [show ⇑f₁ = f from funext fun x => (hBase.jet_block_map_eq_top x).elim fun z y => o (a z x y) (w z x y)] at b
    rw [show ⇑f₂ = fun a => a + f a from funext fun x => (hBase.jet_block_map_eq_top x).elim fun z y => o (c z x y) (by rw [add_mulVec, one_mulVec]; exact add_mem y (w z x y))] at d
    exact ⟨b, d⟩
  obtain ⟨b, l, -⟩ := pl β m
  obtain ⟨r1, r2⟩ := p1 β b m l
  obtain ⟨hImageEq, hEvalFour⟩ := p1 (β * β) (fun a => b (b a)) (fun x v => mulVec_mulVec x β β ▸ m _ (m x v)) fun z a v => mulVec_mulVec z β β ▸ l _ _ (l z a v)
  have hMulVecEq := hUnique (ad r2 (hScaleRel r 31)) ((show H + βᴴ * H * β + (31 + 1) • H' = (1 + β)ᴴ * H * (1 + β) + (31 + 1) • H by
    rw [conjTranspose_add, conjTranspose_one, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, s]
    generalize H * β * β = T
    rw [k]
    module) ▸ ad (ad r r1) (hScaleRel r' 31))
  have hMulVecEqSq := hUnique hEvalFour ((show H + βᴴ * H * β + βᴴ * H * β + (β * β)ᴴ * H * (β * β) = (1 + β * β)ᴴ * H * (1 + β * β) by
    rw [conjTranspose_add, conjTranspose_one, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, conjTranspose_mul, mul_assoc βᴴ βᴴ, s, ← mul_assoc βᴴ, s, ← mul_assoc H,
      add_assoc]) ▸ ad (ad (ad r r1) r1) hImageEq)
  have hBMapsTo : ∀ a ∈ Γ, b a ∈ Γ := fun a v => (hBase.jet_block_map_eq_top a).elim fun z y => (st β m z a v y).elim fun _ w => o w.2 (l z a y) ▸ w.1
  have j : ∀ a ∈ Γ, q (a + b a) = q a + q (b a) := fun a v => by simpa [e a v] using congrFun hMulVecEq a
  have z : ∀ a ∈ Γ, q (b a) = 0 := fun a v => by
    have x : q (a + b (b a)) = q a + q (b a) + q (b a) + q (b (b a)) := congrFun hMulVecEqSq a
    have y := j _ (add_mem v (hBMapsTo a v))
    have w := pr.2 (a + b a) (b a + b (b a))
    rw [_root_.map_add] at y
    rw [show a + b a - (b a + b (b a)) = a - b (b a) by abel] at w
    linarith [j a v, j _ (hBMapsTo a v), pr.2 a (b (b a))]
  have : Finite (Γ.map b) := (hZeroFinite.subset (by rintro _ ⟨a, v, rfl⟩; exact ⟨hBMapsTo a v, z a v⟩) : (Γ.map b : Set G).Finite)
  have : DiscreteTopology Λ.toIntSubmodule := hBase.localShiftPoint.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨hBase.localShiftPoint.2⟩
  obtain ⟨t, n, n0, w⟩ := embed2 Λ.toIntSubmodule (β.mulVecLin.restrictScalars ℝ) m
  have hKerBound := hbStep (LinearMap.ker β.mulVecLin) (n * Nat.card (Γ.map b)) (mul_ne_zero n0 Nat.card_pos.ne') t fun a v => (hBase.jet_block_map_eq_top a).imp fun x y => by
    have c : Nat.card (Γ.map b) • b a = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨b a, a, v, rfl⟩ : Γ.map b)))
    obtain ⟨l, p, q⟩ := w (Nat.card (Γ.map b) • x) ((hBase.ker.1 _).1 (by rw [map_nsmul, ← c]; exact nsmul_mem (l x a y) _))
    exact ⟨l, p, y, by rwa [mul_smul]⟩
  rw [show β = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 hKerBound), mul_zero] at k
  exact ext fun i j => by simpa [sub_eq_zero] using congrFun (congrFun k.symm i) j
theorem height_transform_comp_add_hom (h : G → ℝ) (f : G →+ G) : canonicalHeight3 h ∘ f = canonicalHeight3 (h ∘ f) := funext fun a => by simp only [canonicalHeight3, Function.comp_apply, map_nsmul]
end CanonicalHeights2.P.HermitianFormRigidity
