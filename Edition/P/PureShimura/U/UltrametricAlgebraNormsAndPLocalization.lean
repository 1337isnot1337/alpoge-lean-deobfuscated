/- Reading edition
Introduces ultrametric ℚ_p-algebra norm axioms used to build a normed framework, defines
the localization of a subring at p, and shows the subring embeds into it.
-/

import P.PureShimura.I.IntegralityOfLevelRingsAndLocalizations
import P.PureShimura.P.PadicComparisonAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2.GaloisRepresentationSystem
open AdicBranch Finset IsNoetherNormal
theorem exists_galois_descent_coefficients {Γ S : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] [CommRing S] [IsDomain S] [CharZero S] (a : Γ →* S ≃+* S) {n : ℕ}
    (x : Fin (n + 1) → S) (x0 : x 0 = 1) (li : ∀ c : Fin (n + 1) → S, (∀ i h, a h (c i) = c i) → ∑ i, x i * c i = 0 → ∀ i, c i = 0)
    (sp : ∀ z, ∃ c : Fin (n + 1) → S, (∀ i h, a h (c i) = c i) ∧ z = ∑ i, x i * c i) (d d' : Γ → S)
    (h1 : ∀ h ≠ 1, d h ∈ Ideal.span (Set.range fun y => a h y - y) ∧ d' h ∈ Ideal.span (Set.range fun y => a h y - y))
    (h2 : ∀ h g, a g (d h) = d h) : ∃ Y : Fin (n + 1) → S, (∀ h, ∑ i, x i * a h (Y i) = if h = 1 then ∏ h ∈ {1}ᶜ, d h else 0) ∧
      ∑ h, a h (Y 0) = ∏ h ∈ {1}ᶜ, d h ∧ ∀ g i, (∏ h ∈ {1}ᶜ, d h) ∣ (∏ h ∈ {1}ᶜ, d' h) * a g (Y i) := by
  have am : ∀ g h z, a (g * h) z = a g (a h z) := fun g h z => by rw [map_mul]; rfl
  have a1 : ∀ z, a 1 z = z := fun z => by rw [map_one]; rfl
  let R₀ : AddSubgroup (Γ → S) := (AddMonoidHom.mk' (fun (Y : Fin (n + 1) → S) h => ∑ i, x i * a h (Y i)) fun Y Y' => by
    ext h; simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]).range
  have b : ∀ E F, (fun h => E * a h F) ∈ R₀ := fun E F => by
    obtain ⟨c, c1, rfl⟩ := sp E
    exact ⟨fun i => c i * F, funext fun h => by simp only [AddMonoidHom.mk'_apply, map_mul, c1, sum_mul, mul_assoc]⟩
  let R : Subring (Γ → S) := { R₀ with
    one_mem' := by simpa [Pi.one_def] using b 1 1
    mul_mem' := by
      rintro _ _ ⟨Y, rfl⟩ ⟨Y', rfl⟩
      convert sum_mem (t := univ) fun i _ => sum_mem (t := univ) fun k _ => b (x i * x k) (Y i * Y' k) using 1
      refine Iff.of_eq (congrArg (· ∈ R₀) (funext fun h => ?_))
      simp only [AddMonoidHom.mk'_apply, Pi.mul_apply, sum_mul_sum, Finset.sum_apply, map_mul, mul_mul_mul_comm] }
  have id : ∀ d : Γ → S, (∀ h ≠ 1, d h ∈ Ideal.span (Set.range fun y => a h y - y)) →
      ∃ Y : Fin (n + 1) → S, ∀ h, ∑ i, x i * a h (Y i) = if h = 1 then ∏ h ∈ {1}ᶜ, d h else 0 := fun d m => by
    have : ∀ h ≠ 1, ∃ f ∈ R, f 1 = d h ∧ f h = 0 := fun h z => by
      obtain ⟨c, e⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 (m h z)
      exact ⟨_, sum_mem (t := c.support) fun y _ => sub_mem (b (c y * a h y) 1) (b (c y) y), by
        simp only [← e, Finset.sum_apply, Pi.sub_apply, a1, mul_one, Finsupp.sum, mul_sub], by simp⟩
    choose! f f1 f2 hCombined3 using this
    obtain ⟨Y, e⟩ := R.prod_mem (t := {1}ᶜ) fun h z => f1 h (by simpa using z)
    refine ⟨Y, fun h => (congrFun e h).trans ((Finset.prod_apply _ _ _).trans ?_)⟩
    split_ifs with z
    exacts [prod_congr rfl fun g v => z ▸ f2 g (by simpa using v), prod_eq_zero (by simpa using z) (hCombined3 h z)]
  have hSumInvariant : ∀ z g, a g (∑ h, a h z) = ∑ h, a h z := fun z g =>
    (map_sum _ _ _).trans (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => (am g h z).symm)
  have un : ∀ w : Fin (n + 1) → S, (∀ h, ∑ i, x i * a h (w i) = 0) → ∀ i, w i = 0 := fun w e i => by
    have := li (fun k => ∑ h, a h (w k * ∏ g ∈ {1}ᶜ, a g (w i))) (fun _ => hSumInvariant _) (by
      simp only [mul_sum, map_mul, ← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul, e, zero_mul, sum_const_zero]) i
    have k : ∀ h, a h (w i * ∏ g ∈ {1}ᶜ, a g (w i)) = ∏ g, a g (w i) := fun h => by
      rw [show w i * _ = ∏ g, a g (w i) by rw [Fintype.prod_eq_mul_prod_compl 1, a1], map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => (am h g _).symm
    simpa [k, prod_eq_zero_iff] using this
  obtain ⟨Y, e⟩ := id d fun h z => (h1 h z).1
  obtain ⟨Y', e'⟩ := id d' fun h z => (h1 h z).2
  have pf : ∀ g, a g (∏ h ∈ {1}ᶜ, d h) = ∏ h ∈ {1}ᶜ, d h := fun g => by simp only [map_prod, h2]
  generalize ∏ h ∈ {1}ᶜ, d h = P at *
  generalize ∏ h ∈ {1}ᶜ, d' h = P' at *
  refine ⟨Y, e, ?_, fun g i => ?_⟩
  · simpa [sub_eq_zero] using li (fun k => ∑ h, a h (Y k) - if k = 0 then P else 0)
      (fun k h => by rw [map_sub, hSumInvariant, apply_ite (a h), pf, map_zero]) (by
        simp only [mul_sub, sum_sub_distrib, mul_sum]
        rw [sum_comm]
        simp [e, x0]) 0
  · obtain ⟨Z, q⟩ := sum_mem (t := univ) fun i _ => b (a g⁻¹ (x i)) (a g⁻¹ (Y' i))
    have := congrArg (a g) (un (fun i => a g⁻¹ P' * Y i - P * Z i) (fun h => by
      have q' : ∑ i, x i * a h (Z i) = a g⁻¹ (if h = 1 then P' else 0) := (congrFun q h).trans (by
        rw [← if_congr (conj_eq_one_iff (a := g)) rfl rfl, ← e', Finset.sum_apply, map_sum]
        exact sum_congr rfl fun i _ => by rw [map_mul (a g⁻¹), ← am, ← am, mul_assoc, inv_mul_cancel_left])
      simp only [map_sub, map_mul, mul_sub, sum_sub_distrib, pf, mul_left_comm (x _), ← mul_sum, e, q']
      split_ifs with z
      · rw [z, a1, mul_comm, sub_self]
      · simp) i)
    rw [map_sub, map_mul, map_mul, ← am, mul_inv_cancel, a1, pf, map_zero, sub_eq_zero] at this
    exact ⟨_, this⟩

variable {p : ℕ} [Fact p.Prime]
structure IsUltrametricNorm {A : Type} [CommRing A] [Algebra ℚ_[p] A] (ν : A → ℝ) : Prop where
  nn : ∀ x, 0 ≤ ν x
  one : ν 1 = 1
  add : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)
  mul : ∀ x y, ν (x * y) ≤ ν x * ν y
  smul : ∀ (c : ℚ_[p]) x, ν (c • x) ≤ ‖c‖ * ν x
  zero : ∀ x, ν x = 0 → x = 0
def ofUltrametricNorm {A G : Type} [r : CommRing A] [al : Algebra ℚ_[p] A] [Group G] {ν : A → ℝ} (h : IsUltrametricNorm (p := p) ν) (a : G →* A ≃ₐ[ℚ_[p]] A)
    (χ : G →* ℤ_[p]ˣ) (𝒪 : Set (Subgroup G)) : GaloisBanachAlgebraData p :=
  have hNegLe : ∀ x, ν (-x) ≤ ν x := fun x => by simpa using h.smul (-1) x
  letI : NormedAddCommGroup A := AddGroupNorm.toNormedAddCommGroup
    { toFun := ν
      map_zero' := (by simpa using h.smul 0 0 : ν 0 ≤ 0).antisymm (h.nn 0)
      add_le' := fun x y => (h.add x y).trans (max_le_add_of_nonneg (h.nn x) (h.nn y))
      neg' := fun x => (hNegLe x).antisymm (by simpa using hNegLe (-x))
      eq_zero_of_map_eq_zero' := h.zero }
  letI : NormedCommRing A := { r, this with norm_mul_le := h.mul }
  letI : NormedAlgebra ℚ_[p] A := { al with norm_smul_le := h.smul }
  haveI : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm h.add
  haveI : NormOneClass A := ⟨h.one⟩
  ⟨A, G, a, χ, 𝒪⟩
theorem componentInterval : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem le_pLocalization {O : Subring ℂ} : O ≤ pLocalization p O := fun _ h => ⟨0, by simpa using h⟩
theorem exists_extension_to_pLocalization {O : Subring ℂ} (s : O →+* ℂ) : ∃ s' : pLocalization p O →+* ℂ, ∀ (x : pLocalization p O) (m : ℕ) h, (p : ℂ) ^ m * s' x = s ⟨p ^ m * x, h⟩ := by
  letI := (Subring.inclusion (le_pLocalization (p := p) (O := O))).toAlgebra
  haveI : IsLocalization.Away (p : O) (pLocalization p O) := .mk _ (.of_mul_eq_one ⟨(p : ℂ)⁻¹, 1, by simp [componentInterval]⟩ (Subtype.ext (mul_inv_cancel₀ componentInterval)))
    (fun ⟨x, m, h⟩ => ⟨m, ⟨_, h⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg (fun z : pLocalization p O => z.1) e))⟩
  have us : IsUnit (s p) := (map_natCast s p).symm ▸ (componentInterval (p := p)).isUnit
  refine ⟨IsLocalization.Away.lift (p : O) (g := s) us, fun x m h => ?_⟩
  rw [← IsLocalization.Away.lift_eq (S := pLocalization p O) (p : O) (g := s) us,
    show algebraMap O (pLocalization p O) ⟨_, h⟩ = p ^ m * x from rfl, map_mul, map_pow, map_natCast]
theorem eq_j_of_norm_le {u : Upper p} (φ : ℚ_[p] →+* ℂ) (h : ∀ c : ℤ_[p], u.v.ν (φ c) ≤ 1) : ∀ c, φ c = u.j c := J.eq_j_of_norm_le φ fun c => by
  rcases eq_or_ne c 0 with rfl | z
  · simp
  have q : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h ⟨c * p ^ (-c.valuation), by
    rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation z, ← zpow_add₀ q.ne', add_neg_cancel, zpow_zero]⟩
  rwa [map_mul, map_mul, map_zpow₀, map_zpow₀, map_natCast, u.v.hp.2, inv_zpow, mul_inv_le_iff₀ (zpow_pos q _), one_mul,
    ← Padic.norm_eq_zpow_neg_valuation z] at this
theorem exists_pow_between_prime_zpow {a b : ℝ} (a0 : 0 ≤ a) (h : a < b) : ∃ (k : ℕ) (i : ℤ), a ^ k ≤ (p : ℝ) ^ i ∧ (p : ℝ) ^ i < b ^ k := by
  have q : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hDenPos := a0.trans_lt h
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans q)) ((div_lt_one hDenPos).2 h)
  obtain ⟨i, hZpowLt, hLeZpow⟩ := exists_mem_Ioc_zpow (pow_pos hDenPos k) q
  rw [div_pow, div_lt_iff₀ (pow_pos hDenPos k), lt_inv_mul_iff₀ (one_pos.trans q)] at hk
  rw [zpow_add_one₀ (one_pos.trans q).ne', mul_comm] at hLeZpow
  exact ⟨k, i, le_of_mul_le_mul_left (hk.le.trans hLeZpow) (one_pos.trans q), hZpowLt⟩

end PureShimura2.MainAssembly2.GaloisRepresentationSystem
