/- Reading edition
Combines Taylor and elimination hypotheses for bounded imported models to derive a family
bound controlled by a lifted growth function.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.F.FamilyBoundFromTaylorAndElimination

@[expose] public section

namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction

variable {G : ℕ → ℕ}

private theorem le_growth_of_le_add_two_sq (hG : Good G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem iterate_le_iterate_of_le23 (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from le_growth_of_le_add_two_sq hG (by nlinarith)) hij b

theorem family_bound_of_taylor_elimination : derivativeShiftCoordStep := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', hOrdLe, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have hDPrimeLe : D' ≤ G^[2] (g + n) :=
    hOrdLe.trans (hL.1.1 (le_growth_of_le_add_two_sq hL.1 (by nlinarith)))
  refine ⟨D', hDPrimeLe.trans ((iterate_le_iterate_of_le23 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, hE0Mem, he₀⟩ := elim s n (a * k) hn
  have hEZeroLe : e₀ ≤ G^[2] (g + n + k + a) :=
    hE0Mem.trans (hL.1.1 (le_growth_of_le_add_two_sq hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := le_growth_of_le_add_two_sq hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (le_growth_of_le_add_two_sq hL.1 (by nlinarith)))
    have hDPrimeBound2 : D' ≤ G^[2] (g + n + k + a) := hDPrimeLe.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact le_growth_of_le_add_two_sq hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ hQ3 hk => ?_⟩
  · exact (max_le (hEZeroLe.trans (iterate_le_iterate_of_le23 hL.1 (by norm_num) _)) hsum).trans
      ((iterate_le_iterate_of_le23 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, hdeg, hFrob, hExists5⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (PrimeCoordinates.PrimeFieldClosure p) (Q₀ ^ a) (pow_ne_zero a hQ3) (pow_mem_weightAtMost3 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hdeg.trans (le_max_left _ _), hFrob, fun i =>
    ⟨mem_weightAtMost_of_le (hExists5 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (pow_mem_weightAtMost3 hR₀ a) (triple_form_linear_pow 𝓜 κ hF a) (J i) (hExists5 i).1
  exact ⟨R', mem_weightAtMost_of_le hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end ArithmeticCore.V.Vojta.TransferCertificate
