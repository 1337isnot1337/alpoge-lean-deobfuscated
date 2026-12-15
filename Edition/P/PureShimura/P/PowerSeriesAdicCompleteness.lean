/- Reading edition
Characterizes adic completeness of principal ideals sequentially and transfers it to power
series rings. Also computes power series cardinality, links p-power divisibility in Witt
rings to valuations, and derives an étale reduction property.
-/

import P.PureShimura.U.UniformPeriodIdealGeneration
import P.PureShimura.P.PadicTransferInputStatements
import P.PureShimura.R.ReductiveStructureReductionStatements

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.MainAssembly2.G
open PowerSeries Filter Cardinal
open AdicBranch (Upper)
variable {B : Type} [CommRing B] {z : B}

theorem composeLeft : IsAdicComplete (Ideal.span {z}) B ↔ (∀ x, (∀ n, z ^ n ∣ x - 0) → x = 0) ∧
    ∀ f : ℕ → B, (∀ {m n}, m ≤ n → z ^ m ∣ f m - f n) → ∃ L, ∀ n, z ^ n ∣ f n - L := by
  refine .trans (b := IsHausdorff (Ideal.span {z}) B ∧ IsPrecomplete (Ideal.span {z}) B) ⟨fun h => ⟨h.1, h.2⟩, fun h => { h.1, h.2 with }⟩ ?_
  simp only [isHausdorff_iff, isPrecomplete_iff, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
theorem C_dvd_iff_coeff_dvd {f : B⟦X⟧} : C z ∣ f ↔ ∀ k, z ∣ coeff k f := ⟨fun ⟨g, e⟩ k => ⟨_, e ▸ coeff_C_mul k g z⟩, fun h => by
  choose c e using h
  exact ⟨.mk c, PowerSeries.ext fun k => by rw [coeff_C_mul, coeff_mk, e]⟩⟩
theorem powerSeries_adicComplete (h : IsAdicComplete (Ideal.span {z}) B) : IsAdicComplete (Ideal.span {C z}) B⟦X⟧ := by
  simp only [composeLeft, ← map_pow, C_dvd_iff_coeff_dvd, map_sub] at h ⊢
  refine ⟨fun x d => PowerSeries.ext fun k => h.1 _ fun n => d n k, fun f d => ?_⟩
  choose L e using fun k => h.2 (fun n => coeff k (f n)) fun l => d l k
  exact ⟨.mk L, fun n k => (coeff_mk k L).symm ▸ e k n⟩
theorem card (k : Type) [Semiring k] : #k⟦X⟧ = #k ^ ℵ₀ := (mk_congr (β := ℕ → k) ⟨fun f n => coeff n f, .mk,
  fun _ => PowerSeries.ext fun _ => coeff_mk _ _, fun _ => funext fun _ => coeff_mk _ _⟩).trans (by rw [← power_def, mk_nat])
theorem hundred_le_lam (k : Type) [Semiring k] [Nontrivial k] : 𝔠 ≤ #k⟦X⟧ :=
  (card k).ge.trans' (two_power_aleph0.ge.trans (power_le_power_right (two_le_iff.2 (exists_pair_ne k))))
theorem indicator2 {F A T : Type} [Field F] [Countable F] [CommRing A] [IsDomain A] [Algebra F A] [Uncountable T] (m : ℕ) :
    ∀ g : Fin m → T → A, (∀ i, (g i).Injective) → ∃ b : Fin m → T, AlgebraicIndependent F fun i => g i (b i) := by
  induction m with
  | zero => exact fun _ _ => ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | succ m ih =>
    intro g h
    obtain ⟨b, k⟩ := ih (fun i => g i.succ) fun i => h _
    have : Countable (MvPolynomial (Fin m) F) := mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl))
    have := k.aevalEquiv.surjective.countable
    obtain ⟨c, l⟩ := not_forall.1 fun l => Set.not_countable_univ (((Algebraic.countable (Algebra.adjoin F (Set.range fun i =>
      g i.succ (b i))) A).preimage (h 0)).mono fun c _ => l c)
    exact ⟨Fin.cons c b, (algebraicIndependent_equiv' (finSuccEquiv m) (funext (Fin.cases rfl fun i => by simp))).2
      ((k.option_iff_transcendental (g 0 c)).2 l)⟩
variable {p : ℕ} [Fact p.Prime] (u : Upper p)
theorem pow_dvd_iff_valuation_le {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem witt_adicComplete : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt) : (p : ℝ)⁻¹ < 1)
  simp only [composeLeft, pow_dvd_iff_valuation_le, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.torsion_bound_of_projection_inputs (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.add7 _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)

theorem etale_reduction_holds (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) : AdicBranch.etaleLiftingProperty := fun p _ u w hwArg m R _ t pad dom hEq => by
  have el : ∀ {B A : Type} [CommRing B] [CommRing A] {I : Ideal B} (π : B →+* A), IsAdicComplete I B → (p : B) ∈ I →
      Function.Surjective π → RingHom.ker π = I → ∀ (x : R →+* A) (τ : Fin m → B), (∀ i, π (τ i) = x (t i)) →
        ∃ x' : R →+* B, π.comp x' = x ∧ ∀ i, x' (t i) = τ i := fun π c a s k x τ h => by
    subst k
    obtain ⟨x', e, -⟩ := levelSubgroupEtaleReduction_holds p m R t pad hEq _ _ c a ((π.quotientKerEquivOfSurjective s).symm.toRingHom.comp x) τ fun i =>
      (π.quotientKerEquivOfSurjective s).eq_symm_apply.2 (h i)
    exact ⟨x', RingHom.ext fun r => ((π.quotientKerEquivOfSurjective s).eq_symm_apply.1 (RingHom.congr_fun e.1 r) :), e.2⟩
  have := isDVR_coefficient_ring u
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have l : u.W ≤ w.V.toSubring := fun a k => (hwArg a).2 ((u.hW a).1 k).2
    have s : Function.Surjective ((IsLocalRing.residue w.V).comp (Subring.inclusion l)) :=
      IsLocalRing.residue_surjective.forall.2 fun a => by
        obtain ⟨b, c, d⟩ := u.exists_poly_derivation_extends.2 a ((hwArg a).1 a.2)
        rw [u.v.ν.map_sub] at d
        refine ⟨⟨b, (u.hW b).2 ⟨c, sub_add_cancel b a ▸ (u.v.add7 _ _).trans (max_le d.le ((hwArg a).1 a.2))⟩⟩, Ideal.Quotient.eq.2
          fun k => k.exists_right_inv.elim fun y e => ((mul_le_of_le_one_right (u.v.ν.nonneg _) ((hwArg y).1 y.2)).trans_lt d).ne ?_⟩
        rw [← map_mul, show (b - a) * y = 1 from congrArg Subtype.val e, map_one]
    choose τ h using fun i => s (x (t i))
    obtain ⟨x', e, -⟩ := el _ (witt_adicComplete u) (Ideal.mem_span_singleton_self _) s ((IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective _ s)).trans (p_irreducible_and_associated_pow u).1.maximalIdeal_eq) x τ h
    exact ⟨(Subring.inclusion l).comp x', fun f => ((u.hW _).1 (x' f).2).1, e⟩
  obtain ⟨f, hfSpec, hfEq⟩ := id hEq
  have := (Ideal.span_singleton_prime (p_irreducible_and_associated_pow u).1.ne_zero).2 (p_irreducible_and_associated_pow u).1.prime
  obtain ⟨π, hπ⟩ : ∃ π, π = Ideal.Quotient.mk (Ideal.span {(p : u.W)}) := ⟨_, rfl⟩
  have hKerIffDvd : ∀ a, π a = 0 ↔ (p : u.W) ∣ a := fun a => hπ ▸ Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hMapSurj := map_surjective π (hπ ▸ Ideal.Quotient.mk_surjective)
  have hSeriesKerIffDvd : ∀ a, PowerSeries.map π a = 0 ↔ C (p : u.W) ∣ a := fun a => PowerSeries.ext_iff.trans ((forall_congr' fun k => hKerIffDvd _).trans C_dvd_iff_coeff_dvd.symm)
  have p0 := (map_natCast ((PowerSeries.map π).comp C) p).symm.trans ((hSeriesKerIffDvd _).2 dvd_rfl)
  have := aleph0_lt_mk_iff.1 (aleph0_lt_continuum.trans_le (hundred_le_lam (u.W ⧸ Ideal.span {(p : u.W)})))
  have := (CharP.charP_iff_prime_eq_zero u.v.hp.1).2 p0
  let _ := ZMod.algebra (u.W ⧸ Ideal.span {(p : u.W)})⟦X⟧ p
  obtain ⟨b, hb⟩ := indicator2 (F := ZMod p) m (fun i g => C (π (x (t i))) + X * g) fun i _ _ e =>
    mul_left_cancel₀ X_ne_zero (add_left_cancel e)
  obtain ⟨G, g1, g2⟩ := el constantCoeff (I := .span {X}) inferInstance (p0.symm ▸ zero_mem _) constantCoeff_surj (Ideal.ext fun _ =>
    (Ideal.mem_span_singleton.trans X_dvd_iff).symm) (π.comp x) (fun i => C (π (x (t i))) + X * b i) fun i => by simp
  choose c hc using fun i => hMapSurj (b i)
  obtain ⟨F, f1, f2⟩ := el (PowerSeries.map π) (powerSeries_adicComplete (witt_adicComplete u)) (map_natCast (C (R := u.W)) p ▸ Ideal.mem_span_singleton_self _) hMapSurj
    (Ideal.ext fun a => (hSeriesKerIffDvd a).trans Ideal.mem_span_singleton.symm) G (fun i => C (x (t i)) + X * c i) fun i => by simp [g2, hc]
  refine ⟨F, (levelSubgroupEtaleReduction_holds p m R t pad hEq _ _ (witt_adicComplete u) (Ideal.mem_span_singleton_self _) _ _ fun _ => rfl).unique ⟨?_, fun i => by
    simp [f2]⟩ ⟨rfl, fun _ => rfl⟩, fun r d => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  · rw [← hπ, ← g1, ← f1]
    exact RingHom.ext fun r => (congrArg π (coeff_zero_eq_constantCoeff_apply (F r)).symm).trans
      ((coeff_map π 0 (F r)).symm.trans (coeff_zero_eq_constantCoeff_apply _))
  obtain ⟨H, hH⟩ : ∃ H : R ⧸ Ideal.span {(p : R)} →+* _, ∀ r, H (Ideal.Quotient.mk _ r) = G r := ⟨Ideal.Quotient.lift _ G
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker G)).2 ((map_natCast G p).trans p0)), fun _ => rfl⟩
  let _ := f.toAlgebra
  have : Algebra.Etale _ _ := hfSpec
  have := RingHom.ker_isPrime H
  have e : H.comp f = (MvPolynomial.aeval fun i => C (π (x (t i))) + X * b i).toRingHom :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [hfEq, hH, g2]
  refine (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := MvPolynomial (Fin m) (ZMod p)) ⊥ (RingHom.ker H) bot_le (le_antisymm
    (Ideal.comap_mono bot_le) fun P k => hb.eq_zero_of_aeval_eq_zero P ((RingHom.congr_fun e P).symm.trans k) ▸ zero_mem _)).ge
      ((hH r).trans ((RingHom.congr_fun f1 r).symm.trans ((hSeriesKerIffDvd _).2 ?_)))
  rwa [map_natCast]

end PureShimura2.MainAssembly2.G
