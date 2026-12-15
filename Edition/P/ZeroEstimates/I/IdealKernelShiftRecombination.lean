/- Reading edition
Defines a modular shift-and-recombination map along a two-generator kernel ideal, proves
it preserves ring-homomorphism images, establishes nondegeneracy and independence from
auxiliary variables, and bounds its integer-lift wrap-around probability.
-/

module
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.C.CoordinateCongruencesAndFiberCounts
public import P.ZeroEstimates.S.ShiftedLiftOverflowBound

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates
open AuxiliaryTheory.PrimeCoordinates.FiniteProbability AuxiliaryTheory.PrimeCoordinates.Locality

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem map_eq_of_coordReduce_eq2 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : coordReduce b q t = coordReduce b q t') : ι t = ι t' := by
  have h1 : coordReduce b q (t - t') = 0 := by
    have e := map_sub (coordReduceHom b q) t t'
    simp only [coordReduceHom_apply] at e
    rw [e, h, sub_self]
  rw [coordReduce_eq_zero_iff] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem mem_ker_of_span {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem natCast_mem_ker_of_dvd {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem map_integerLift_eq_of_mod_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : ResidueVector D q} {l : ResidueVector D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (lift2 b x) = ι (lift2 b l) := by
  apply map_eq_of_coordReduce_eq2 ι b hs
  funext j
  simp only [coordReduce, repr_integerLift, Int.cast_natCast]
  exact hx j

private theorem map_integerLift_coordReduce {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (lift2 b (coordReduce b q t)) = ι t :=
  map_eq_of_coordReduce_eq2 ι b hq (coordReduce_integerLift b _)

private theorem map_integerLift_shiftByElement2 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : ResidueVector D q) (t : O) : ι (lift2 b (shiftByElement b x t)) = ι (lift2 b x) + ι t := by
  rw [← map_add]
  apply map_eq_of_coordReduce_eq2 ι b hq
  rw [coordReduce_integerLift, coordReduce_add, coordReduce_integerLift]
  rfl

def combineShiftMod (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : ResidueVector D N₁) (r : ResidueVector D ρ)
    (z : ResidueVector D M) : ResidueVector D N :=
  coordReduce b N (lift2 b (shiftByElement b x (π * lift2 b r)) + (s : O) * lift2 b z)

theorem map_integerLift_combineShiftMod {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hSDvdN : s ∣ N₁) {x : ResidueVector D N₁}
    {l : ResidueVector D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : ResidueVector D ρ)
    (z : ResidueVector D M) : ι (lift2 b (combineShiftMod b π s N x r z)) = ι (lift2 b l) := by
  obtain ⟨hPiMemKer, hsk⟩ := mem_ker_of_span hπ
  have hReductionN := natCast_mem_ker_of_dvd hsk (show s ∣ N from ⟨M, hNM⟩)
  have hStepAux9 := natCast_mem_ker_of_dvd hsk hSDvdN
  unfold combineShiftMod
  rw [map_integerLift_coordReduce ι b hReductionN, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    map_integerLift_shiftByElement2 ι b hStepAux9, map_mul, RingHom.mem_ker.mp hPiMemKer, zero_mul, add_zero]
  exact map_integerLift_eq_of_mod_eq ι b hsk hx

theorem nondegenerate_indep_combineShiftMod {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hSDvdN : s ∣ N₁) (hSDvdRho : s ∣ ρ)
    {L : SampleDomain → ResidueVector D N} (hL : Uniform2 L) {X₁ : SampleDomain → ResidueVector D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : SampleDomain → ResidueVector D ρ} {Z' : SampleDomain → ResidueVector D M} (hNormEq14 : Uniform2 fun ω => (R ω, Z' ω)) {Δ : Type} {W : SampleDomain → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (hLiftIndep : Indep (fun ω => ι (lift2 b (L ω))) W) :
    Uniform2 (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨hPiMemKer, hsk⟩ := mem_ker_of_span hπ
  have hReductionN := natCast_mem_ker_of_dvd hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := CoordinateLifts.exists_uniform_shifted_lift_fiber_card ι b hπ hNM hSDvdN hSDvdRho (D := D)
  have hK : ∀ (x : ResidueVector D N₁) (c : ResidueVector D N),
      (Finset.univ.filter fun e : ResidueVector D ρ × ResidueVector D M => combineShiftMod b π s N x e.1 e.2 = c).card =
        if ι (lift2 b c) = ι (lift2 b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × ResidueVector D N × ResidueVector D N₁ => p.2.2)
  have hLiftEq : ∀ ω, ι (lift2 b (X₁ ω)) = ι (lift2 b (L ω)) := fun ω => map_integerLift_eq_of_mod_eq ι b hsk (hX ω)
  have key : ∀ (c : ResidueVector D N) (w : Δ),
      prob (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (ResidueVector D ρ × ResidueVector D M) * prob (fun ω => ι (lift2 b (L ω)) = ι (lift2 b c)) *
          prob (fun ω => W ω = w) := by
    intro c w
    have e1 := prob_eq_average_of_indep_uniform hNormEq14 hi (fun (sample2 : Δ × ResidueVector D N × ResidueVector D N₁) (e : ResidueVector D ρ × ResidueVector D M) =>
      combineShiftMod b π s N sample2.2.2 e.1 e.2 = c ∧ sample2.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : ResidueVector D ρ × ResidueVector D M, prob (fun ω => combineShiftMod b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : ResidueVector D N₁, if combineShiftMod b π s N x e.1 e.2 = c then prob (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => combineShiftMod b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.pair2 hW).comp (fun p => combineShiftMod b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [prob_eq_sum_over_fibers hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact Locality.prob_congr fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact prob_eq_zero fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have hSumEq : ∀ x : ResidueVector D N₁, (∑ e : ResidueVector D ρ × ResidueVector D M,
        if combineShiftMod b π s N x e.1 e.2 = c then prob (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (lift2 b c) = ι (lift2 b x) then (K₀ : ℝ) * prob (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [hSumEq]
    have hA' : Loc fun ω => ι (lift2 b (L ω)) = ι (lift2 b c) ∧ W ω = w :=
      (hL.1.pair2 hW).comp (fun p => ι (lift2 b p.1) = ι (lift2 b c) ∧ p.2 = w)
    have hSumIf : (∑ x : ResidueVector D N₁, if ι (lift2 b c) = ι (lift2 b x) then (K₀ : ℝ) * prob (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * prob (fun ω => ι (lift2 b (L ω)) = ι (lift2 b c) ∧ W ω = w) := by
      rw [prob_eq_sum_over_fibers hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine Locality.prob_congr fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← hLiftEq ω, h.2]
        exact hx.symm
      · have h0 : prob (fun ω => (ι (lift2 b (L ω)) = ι (lift2 b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          prob_eq_zero fun ω h => hx (by rw [← h.2, hLiftEq ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [hSumIf]
    have hIndicator := prob_and_eq_of_indep hLiftIndep (fun k => k = ι (lift2 b c)) w
    rw [hIndicator]
    ring
  have hLoc : Loc fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.pair2 hNormEq14.1).comp (fun p => combineShiftMod b π s N p.1 p.2.1 p.2.2)
  obtain ⟨rangeSet, hRange⟩ := exists_finset_range hW
  have hProbEq2 : ∀ c : ResidueVector D N, prob (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (ResidueVector D ρ × ResidueVector D M) * prob (fun ω => ι (lift2 b (L ω)) = ι (lift2 b c)) := by
    intro c
    have hA : Loc fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) = c := hLoc.comp (fun d => d = c)
    rw [prob_eq_sum_over_fibers hA hW hRange]
    simp_rw [key]
    rw [← Finset.mul_sum, sum_projections_eq_self hW hRange, mul_one]
  have hLiftAdd : ∀ a a' : ResidueVector D N, ι (lift2 b (a + a')) = ι (lift2 b a) + ι (lift2 b a') := by
    intro a a'
    rw [← map_add]
    apply map_eq_of_coordReduce_eq2 ι b hReductionN
    rw [coordReduce_integerLift, coordReduce_add, coordReduce_integerLift, coordReduce_integerLift]
  have h0 : ι (lift2 b (0 : ResidueVector D N)) = 0 := by
    have := hLiftAdd 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : ResidueVector D N, (Finset.univ.filter fun l : ResidueVector D N => ι (lift2 b l) = ι (lift2 b c)).card =
      (Finset.univ.filter fun l : ResidueVector D N => ι (lift2 b l) = ι (lift2 b (0 : ResidueVector D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := hLiftAdd (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination hLiftAdd l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : ResidueVector D N, prob (fun ω => ι (lift2 b (L ω)) = ι (lift2 b c)) =
      prob (fun ω => ι (lift2 b (L ω)) = ι (lift2 b (0 : ResidueVector D N))) := by
    intro c
    have ha := prob_pred_eq_sum hL.1 (fun l => ι (lift2 b l) = ι (lift2 b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := prob_pred_eq_sum hL.1 (fun l => ι (lift2 b l) = ι (lift2 b (0 : ResidueVector D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : ResidueVector D N, prob (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (ResidueVector D N) := by
    have hProbEq : ∀ c : ResidueVector D N, prob (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        prob (fun ω => combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [hProbEq2, hProbEq2, hpr c]
    have hsum := sum_projections_eq_self hLoc (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [hProbEq] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [hProbEq c]
    have hpos : (0 : ℝ) < Fintype.card (ResidueVector D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨hLoc, hκ⟩, hLoc, hW, fun c w => ?_⟩
  rw [key, hProbEq2]

theorem prob_combineShiftMod_lift_ne_le (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hSDvdN : s ∣ N₁) {X₁ : SampleDomain → ResidueVector D N₁} {R : SampleDomain → ResidueVector D ρ} {Z' : SampleDomain → ResidueVector D M}
    (hDataZ : Uniform2 Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    prob (fun ω => lift2 b (combineShiftMod b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      lift2 b (shiftByElement b (X₁ ω) (π * lift2 b (R ω))) + (s : O) * lift2 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  CoordinateLifts.shifted_lift_overflow_prob_le b hNM hSDvdN hDataZ
    (indep_of_determined_right hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end ZeroEstimates.Field
