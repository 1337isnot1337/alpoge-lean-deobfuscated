/- Reading edition
Constructs characteristic-p theta data with a residue-power transformation law and relates
the reduction hypothesis to inertia acting on torsion.
-/

import P.AdditionalResults.F.FrobeniusResiduePowerTheta
import P.AdditionalResults.G.GaloisActionOnLevelFourCoords

namespace PeriodLatticeRealization

open Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic Torsion5.TwistedTheta Polynomial diagonalEqualizer diagonalEqualizer.K diagonalEqualizer.K.Injectivity

theorem exists_level_four_theta_relation {L : ComplexSubfield} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : AlgNumbers →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (hDvdEight : 8 ∣ r) (u : IsNondegenerateTheta ε fun b : LayeredIndex (Fin g) r => X.θ (hpq2 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : RatCharSpace (Fin g) → F), RiemannThetaRelations E' θ' ∧
      NonvanishingOnTorsionCosets 2 θ' ∧ HasPrimitiveRootValues E' ∧ ∀ τ q, q ≠ 0 → ActsByResiduePower ε q τ.1 → FixesTorsion X.Φ τ 32 → ∀ a a' : RatCharSpace (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, levelThetaCoord 4 E' θ' a b ^ q = c * levelThetaCoord 4 E' θ' a' b := by
  have h := satisfiesRiemannRelations_of_model X.hFinMod
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := RationalLattice.exists_residue_field_reduction ε
  obtain ⟨m, ϑ, m0, hθ, hBound⟩ := exists_rescale_nonvanishing_reduction hR hρ t h hDvdEight r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_embed_exp_eq_one h s).le⟩
  have k := reduced_theta_structure ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_of_char_ne_two (F := F) t
  have s := k.specMapOfRingHom t' hDvdEight r₀ hBound
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : RiemannThetaRelations (fun s => ε (E s)) fun a => ε (ϑ a) := reduced_theta_structure (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : LayeredIndex (Fin g) 4, ε (ϑ (a + hpq2 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.hFinMod.sg.thetaTorsion_ne_zero (m := 4) (by decide) four_ne_zero (withTensor ((4 : ℚ)⁻¹ • a)))
    rw [RowIndex.level_four_coord_eq_embedded_value X.hFinMod, levelThetaCoord, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := partition_path_of_char_ne_two k t' s fun a => by
    obtain ⟨b, o⟩ := exists_unit_norm_shift k' two (norm_embed_exp_eq_one h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.hFinMod.ex, Transcendence.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : RatCharSpace (Fin g) → LayeredIndex (Fin g) 4 → R,
      (∀ a b, levelThetaCoord 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, levelThetaCoord 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (hyPolar (hpq2 b) (4 • a)) * ϑ (4 • a + hpq2 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [levelThetaCoord, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := stepFiber.galois_coord_proportional_of_fixes X fx u
  simp only [v]
  refine (reduction_pow_proportional hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using exists_levelCoord_ne_zero k s' a)
    (by simpa only [v] using exists_levelCoord_ne_zero k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : ComplexSubfield} [NumberField L] {e : AlgNumbers →+* ℂ} {E : ℚ → AlgNumbers} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : AlgNumbers →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hDvdEight : 8 ∣ r)
include t r₀ hDvdEight

theorem fixesTorsion_of_coprime (u : IsNondegenerateTheta ε fun b : LayeredIndex (Fin g) r => X.θ (hpq2 b)) {τ} (f : ActsByResiduePower ε 1 τ.1)
    (fx : FixesTorsion X.Φ τ 32) {N} (n : ¬ p ∣ N) : FixesTorsion X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := exists_level_four_theta_relation X t r₀ hDvdEight u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (Injectivity.inj h (two_ne_zero_of_char_ne_two t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem taggedIndex_of_fixes_torsion (u : ∀ τ : absoluteGaloisGroup L, ActsByResiduePower ε 1 τ.1 → ∀ j, FixesTorsion X.Φ τ (2 ^ j)) :
    IsNondegenerateTheta ε fun b : LayeredIndex (Fin g) r => X.θ (hpq2 b) := fun c => by
  obtain ⟨a, -, z, m⟩ := exists_half_period_padic_max X.mollify X.hFinMod (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (hpq2 c)).2
  obtain ⟨d, hd⟩ := LatticeResidues.exists_residue_mod_lattice r₀ (c := hpq2 c + b) (by
    rw [smul_add]
    exact add_mem (LatticeResidues.nsmul_torsion_rep_mem r₀ c) (nsmul_mem_lattice_of_dvd2 (.trans (by decide) hDvdEight) hb))
  have := (satisfiesRiemannRelations_of_model X.hFinMod).thetaRel.remaining_condition (hpq2 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, norm_embed_exp_eq_one (satisfiesRiemannRelations_of_model X.hFinMod), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (nsmul_mem_lattice_of_dvd2 (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end PeriodLatticeRealization
