/- Reading edition
Provides generator lemmas for subrings with an inverted integer and iterated growth
bounds, then combines lifting, kernel, component and resolution statements to prove a
uniform syzygy bound.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial Matrix ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 AlgebraicTools
open scoped Nat

theorem bounded_mono189 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem small_mono23 {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : Small2 g A) : Small2 g' A :=
  ⟨hA.1.trans h, fun m i => bounded_mono189 h (hA.2 m i)⟩

theorem SmallHomogeneousPresentation.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : SmallHomogeneousPresentation w g ta tb D)
    (h : g ≤ g') : SmallHomogeneousPresentation w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨small_mono23 h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.taBounds k).1, (hD.taBounds k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.tbBounds l).1, (hD.tbBounds l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem graded_sum_elim {E : IndependentParameterField} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.StructuralData s y) (hw : E.StructuralData s w) : E.StructuralData (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, bounded_mono189 (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, bounded_mono189 (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def genElement (N : ℕ) (i : ι) : adjoinWithInverse N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem coe_aeval_genElement (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (genElement w N) P : adjoinWithInverse N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (genElement w N) (adjoinWithInverse N w).subtype.toIntAlgHom) P

theorem isUnit_natCast_of_dvd (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : adjoinWithInverse N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem generates_genElement (hN : N ≠ 0) : generatesAfterInverting N (genElement w N) := by
  have key : ∀ b ∈ adjoinWithInverse N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [coe_aeval_genElement, ← hP]; simp)⟩

end Away

theorem quadratic_le_iterate_add_two {G : ℕ → ℕ} (hG : Good G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.lowerTail g).trans_le (hG.1 h)
  exact hG.val_prod_le_add (two_mul g ▸ hG.val_add_le h h) h₁

theorem syzygy_bound_of_ingredients (hReduction49 : syzygyLiftStatement) (hrel : kernelPresentationStatement)
    (hcomp : twistedComponentKernelStatement) (hgen : homogeneousPresentationStatement) (hDecomp40 : resolutionAssemblyStatement)
    {G G' : ℕ → ℕ} (hLift48 : IteratedLift 1 G G') (hSyzygy : SyzygyModuloIdealStatement G) (hR : BoundedDifferenceChartEquations G) :
    hasUniformSyzygyBound G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := hLift48.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.iterate_growth_le_tower (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.iterate_growth_bound2 (x := x) (hy.2.1.trans (hG.le_growth_iterate _ _))
      (hG.iterate_growth_le_tower (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.iterate_growth_le_tower (by omega) le_rfl).trans (hLift48.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : adjoinWithInverse N w) := fun h =>
    isUnit_natCast_of_dvd w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.iterate_growth_le_tower (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have hW := isUnit_natCast_of_dvd w hN dvd_rfl
  have hB := generates_genElement w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.growth_le_step (hG.val_add_le (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, hFSpec⟩ := hR E (s + s) _ _ (graded_sum_elim hy hw)
  obtain ⟨h, hh, hHSpec⟩ := hR E s _ w hw
  have hIdealEq : 𝔞 = Ideal.span (Set.range fun j => specializeRight3 c (genElement w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (genElement w N) y f hB hW
      (hunit ((hle hs₂ (by omega)).trans (hG.lowerTail _).le)) (fun j => (hf j).1) hFSpec
  obtain ⟨n, coeffs9, D, hD, hDSpec⟩ := hgen c ι _ (genElement w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v hWitness d l _ => by
      unfold shiftedHomogeneousComponent
      split_ifs
      exacts [hhom _ (hWitness l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.val_add_le (hs₂.trans' (hG.lowerTail (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => bounded_mono189 (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, hIdealEq,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, hCSpec, hdiff, hex, hP⟩ := hDecomp40 c (adjoinWithInverse N w) (Fintype.card c)
    (fun j _ _ ta tb D => SmallHomogeneousPresentation (genElement w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := hReduction49 G hSyzygy c ι _ _ N (G s)! (x j) a b (genElement w N) h A
        hB hW (hunit ((hle hs₁ (by omega)).trans (hG.lowerTail _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [coe_aeval_genElement]; exact (hh i).1),
          bounded_mono189 (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => hHSpec F (by
          rw [RingHom.mem_ker, ← coe_aeval_genElement w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, coeffs9, D', hD', hDSpec2⟩ := hgen c ι _ (genElement w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (specializeRight3 c (genElement w N))).mulVecLin) A'
        (fun l => ⟨(hD.tbBounds l).1,
          (hD.tbBounds l).2.trans (Int.ofNat_le.mpr (hG.lowerTail _).le)⟩)
        (fun v hWitness d => hcomp c _ _ _ ta tb _ hD.homogeneous v hWitness d) hA' hiff
      exact ⟨n, coeffs9, D', hD'.mono (quadratic_le_iterate_add_two hG (hG.growth_le_step le_rfl)), hDSpec2⟩)
    1 n _ coeffs9 D (hD.mono (quadratic_le_iterate_add_two hG le_rfl))
  refine succ_threshold_works _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, hCSpec, fun v => ?_⟩
    (fun j hj => isExactAbove_of_exact (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).taBounds l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.lowerTail _).trans_le ((hG.iterate_growth_le_tower (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (hDSpec _).mpr ⟨_, rfl⟩ _ trivial
  · intro hWitness
    obtain ⟨z, hz⟩ := (hDSpec (v ∘ Fin.cast h₀.symm)).mp fun k _ => hWitness _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end ArithmeticCore.AbelianHeights2.WittVectors2
