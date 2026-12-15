/- Reading edition
Uses iterated forward differences of twisted section dimensions to establish eventual
constancy of line degrees and derive the generic line degree formulas.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Filter

namespace ArithmeticCore.MilnorWood2.Normalization2

private lemma map_iterated_fwd_diff {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma iterated_fwd_diff_sub2 (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : BranchedDomain X (n + 1)}

private lemma generic_line_degree_of_eventually_eq (hl : GenericLineFacts) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 φ = b) : U.genericLineDegree φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold BranchedDomain.genericLineDegree
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma eventually_dim_fwd_diff_eq (hl : BoxEstimates) (hc : GeometricInputs2) (hU : U.IsFiniteCover) {B : X → ℝ}
    (hB : U.IsLogSumOfSquares B) : ∀ᶠ L in genericFlagFilter n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.bergmanSpaceWithPotential (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.indexWeight + (U.joinedRays L).degree3 B + (U.joinedRays L).genus2 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.pointConsequence n X U B hU hB] with L hL hG m hm
  obtain ⟨hDegree40, hProp, -, -, hCoeffVanish7, -⟩ := hL
  have h := congrFun (map_iterated_fwd_diff (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.bergmanSpaceWithPotential (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.riemannRochStep X (U.joinedRays L) B m hDegree40 (hCoeffVanish7 B hB) hm, hProp]

private lemma eventually_line_degree_zero (hl : BoxEstimates) (hU : U.IsFiniteCover) :
    ∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.joinedRays L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma exists_eventual_line_degree (hl : BoxEstimates) (hc : GeometricInputs2) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) : ∃ b : ℝ, ∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := eventually_dim_fwd_diff_eq hl hc hU ((hl.hData27 (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.bergmanSpaceWithPotential (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.bergmanSpaceWithPotential ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [eventually_dim_fwd_diff_eq hl hc hU hB, h0, eventually_line_degree_zero hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, eventually_line_degree_zero hl hU⟩
  | add φ ψ hφ hψ hExistsB hExistsBPrime =>
    obtain ⟨b, hb⟩ := hExistsB
    obtain ⟨b', hb'⟩ := hExistsBPrime
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨hDegree40, -, -, -, -, hHomogeneous21, -⟩ := hL
    rw [(((hl.degree X (U.joinedRays L) hDegree40).2.2.2.2 φ (hHomogeneous21 φ hφ)).2.2.1 ψ (hHomogeneous21 ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨hDegree40, -, -, -, -, hHomogeneous21, -⟩ := hL
    rw [((hl.degree X (U.joinedRays L) hDegree40).2.2.2.2 φ (hHomogeneous21 φ hφ)).2.1 a, h1]

theorem generic_line_degree_step : GenericLineDegreeStep := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.IsAdmissibleFunction φ → ∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 φ = U.genericLineDegree φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := exists_eventual_line_degree hl hc hU hφ
    rwa [generic_line_degree_of_eventually_eq hl.line hb]
  have hLine := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply generic_line_degree_of_eventually_eq hl.line
    filter_upwards [key φ hφ, hLine] with L h1 hL
    obtain ⟨hDegree40, -, -, -, -, hHomogeneous21, -⟩ := hL
    rw [((hl.degree X (U.joinedRays L) hDegree40).2.2.2.2 φ (hHomogeneous21 φ hφ)).2.1 a, h1]
  · apply generic_line_degree_of_eventually_eq hl.line
    filter_upwards [key φ hφ, key ψ hψ, hLine] with L h1 h2 hL
    obtain ⟨hDegree40, -, -, -, -, hHomogeneous21, -⟩ := hL
    rw [(((hl.degree X (U.joinedRays L) hDegree40).2.2.2.2 φ (hHomogeneous21 φ hφ)).2.2.1 ψ (hHomogeneous21 ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and hLine).exists
    obtain ⟨hDegree40, -, -, -, hCoeffVanish7, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.joinedRays L) hDegree40).2.2.2.1 B (hCoeffVanish7 B hB)
  · obtain ⟨L, h1⟩ := (eventually_dim_fwd_diff_eq hl hc hU hB).exists
    exact ((hd n _).1 U.indexWeight ((U.joinedRays L).degree3 B + (U.joinedRays L).genus2) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := eventually_dim_fwd_diff_eq hl hc hU ((hl.hData27 (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((eventually_dim_fwd_diff_eq hl hc hU hB).and
      (h0.and ((eventually_line_degree_zero hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α)) : ℝ) - dim (U.bergmanSpaceWithPotential ((m : ℝ) • U.α)))).1 0
      (U.genericLineDegree B) fun m hm => by
        rw [iterated_fwd_diff_sub2, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end ArithmeticCore.MilnorWood2.Normalization2
