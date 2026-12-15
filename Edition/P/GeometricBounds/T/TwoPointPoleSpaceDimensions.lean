/- Reading edition
Studies spaces with prescribed orders at two points, proves dimension invariance under
shifts by a principal divisor and computes the codimension of each vanishing ideal.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace two_point_dimension_from_inputs

section basic
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inj (p : K →ₐ[k] k⸨X⸩) : Function.Injective p := p.toRingHom.injective

theorem orderTop_map_mul (p : K →ₐ[k] k⸨X⸩) (a b : K) :
    (p (a * b)).orderTop = (p a).orderTop + (p b).orderTop := by
  rw [map_mul, HahnSeries.orderTop_mul]

theorem min_orderTop_le_map_add (p : K →ₐ[k] k⸨X⸩) (a b : K) :
    min (p a).orderTop (p b).orderTop ≤ (p (a + b)).orderTop := by
  rw [map_add]; exact HahnSeries.min_orderTop_le_orderTop_add

theorem algebraMap_laurent_eq_C5 (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem orderTop_map_const_nonneg (p : K →ₐ[k] k⸨X⸩) (c : k) : 0 ≤ (p (algebraMap k K c)).orderTop := by
  rw [AlgHom.commutes, algebraMap_laurent_eq_C5, ← mul_one (HahnSeries.C c), HahnSeries.C_mul_eq_smul]
  have := HahnSeries.orderTop_smul_not_lt c (1 : k⸨X⸩)
  rw [HahnSeries.orderTop_one] at this
  exact not_lt.mp this

theorem orderTop_map_eq_order_of_ne_zero (p : K →ₐ[k] k⸨X⸩) {a : K} (ha : a ≠ 0) :
    (p a).orderTop = (((p a).order : ℤ) : WithTop ℤ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero p).mpr ha)).symm

theorem le_order_of_le_orderTop (p : K →ₐ[k] k⸨X⸩) {a : K} {c : ℤ} (ha : a ≠ 0)
    (h : (c : WithTop ℤ) ≤ (p a).orderTop) : c ≤ (p a).order := by
  rw [orderTop_map_eq_order_of_ne_zero p ha] at h; exact WithTop.coe_le_coe.mp h

theorem orderTop_map_pow (p : K →ₐ[k] k⸨X⸩) {u : K} {o : ℤ} (h : (p u).orderTop = o) (s : ℕ) :
    (p (u ^ s)).orderTop = ((s * o : ℤ) : WithTop ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, orderTop_map_mul, ih, h, ← WithTop.coe_add]; congr 1; push_cast; ring

theorem orderTop_map_inv (p : K →ₐ[k] k⸨X⸩) {u : K} {o : ℤ} (hu : u ≠ 0) (h : (p u).orderTop = o) :
    (p u⁻¹).orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have h1 := orderTop_map_mul p u u⁻¹
  rw [mul_inv_cancel₀ hu, map_one, HahnSeries.orderTop_one, h, orderTop_map_eq_order_of_ne_zero p (inv_ne_zero hu),
    ← WithTop.coe_add] at h1
  have h2 : o + (p u⁻¹).order = 0 := by exact_mod_cast h1.symm
  rw [orderTop_map_eq_order_of_ne_zero p (inv_ne_zero hu)]; exact_mod_cast (by omega : (p u⁻¹).order = -o)

def ring (p : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  carrier := {y | 0 ≤ (p y).orderTop}
  mul_mem' {a b} ha hb := by
    show 0 ≤ (p (a * b)).orderTop
    rw [orderTop_map_mul]; exact add_nonneg ha hb
  one_mem' := by show 0 ≤ (p 1).orderTop; rw [map_one, HahnSeries.orderTop_one]
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (min_orderTop_le_map_add p a b)
  zero_mem' := by show 0 ≤ (p 0).orderTop; simp
  neg_mem' {a} ha := by
    show 0 ≤ (p (-a)).orderTop; rw [map_neg, HahnSeries.orderTop_neg]; exact ha
  mem_or_inv_mem' y := by
    by_cases hy : y = 0
    · left; show 0 ≤ (p y).orderTop; simp [hy]
    have h1 := orderTop_map_mul p y y⁻¹
    rw [mul_inv_cancel₀ hy, map_one, HahnSeries.orderTop_one, orderTop_map_eq_order_of_ne_zero p hy,
      orderTop_map_eq_order_of_ne_zero p (inv_ne_zero hy), ← WithTop.coe_add] at h1
    have h2 : (p y).order + (p y⁻¹).order = 0 := by exact_mod_cast h1.symm
    by_cases h3 : 0 ≤ (p y).order
    · left; show 0 ≤ (p y).orderTop; rw [orderTop_map_eq_order_of_ne_zero p hy]; exact_mod_cast h3
    · right; show 0 ≤ (p y⁻¹).orderTop; rw [orderTop_map_eq_order_of_ne_zero p (inv_ne_zero hy)]
      exact_mod_cast (by omega : 0 ≤ (p y⁻¹).order)

theorem shift {c o : ℤ} {x : WithTop ℤ} (h : (c : WithTop ℤ) ≤ x) :
    ((c + o : ℤ) : WithTop ℤ) ≤ (o : WithTop ℤ) + x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp h; omega)

theorem regularOffPair_pow {i j : K →ₐ[k] k⸨X⸩} {u : K} (hu : IsRegularOffPair i j u) (s : ℕ) :
    IsRegularOffPair i j (u ^ s) := fun P hk h1 h2 => pow_mem (hu P hk h1 h2) s

def V (i j : K →ₐ[k] k⸨X⸩) (α β : ℤ) : Submodule k K where
  carrier := {h | IsRegularOffPair i j h ∧ ((-α : ℤ) : WithTop ℤ) ≤ (i h).orderTop ∧
    ((-β : ℤ) : WithTop ℤ) ≤ (j h).orderTop}
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨hBScaled, hBTag, hBCard⟩
    exact ⟨fun P hk h1 h2 => add_mem (a1 P hk h1 h2) (hBScaled P hk h1 h2),
      le_trans (le_min a2 hBTag) (min_orderTop_le_map_add i a b), le_trans (le_min a3 hBCard) (min_orderTop_le_map_add j a b)⟩
  zero_mem' := ⟨fun P _ _ _ => P.zero_mem, by simp, by simp⟩
  smul_mem' := by
    rintro c h ⟨h1, h2, h3⟩
    refine ⟨fun P hk p1 p2 => ?_, ?_, ?_⟩
    · rw [Algebra.smul_def]; exact mul_mem (hk c) (h1 P hk p1 p2)
    · show _ ≤ (i (c • h)).orderTop
      rw [Algebra.smul_def, orderTop_map_mul]; exact le_add_of_nonneg_of_le (orderTop_map_const_nonneg i c) h2
    · show _ ≤ (j (c • h)).orderTop
      rw [Algebra.smul_def, orderTop_map_mul]; exact le_add_of_nonneg_of_le (orderTop_map_const_nonneg j c) h3

theorem mem_V_iff {i j : K →ₐ[k] k⸨X⸩} {α β : ℤ} {h : K} : h ∈ V i j α β ↔ IsRegularOffPair i j h ∧
    ((-α : ℤ) : WithTop ℤ) ≤ (i h).orderTop ∧ ((-β : ℤ) : WithTop ℤ) ≤ (j h).orderTop :=
  Iff.rfl

theorem eq_two_point_space_of_mem_iff {i j : K →ₐ[k] k⸨X⸩} {α β : ℤ} (W : Submodule k K) (hW : ∀ h, h ∈ W ↔ h = 0 ∨
    IsRegularOffPair i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) : W = V i j α β := by
  ext h
  by_cases hh : h = 0
  · subst hh; exact ⟨fun _ => Submodule.zero_mem _, fun _ => (hW 0).2 (Or.inl rfl)⟩
  · rw [hW, mem_V_iff, orderTop_map_eq_order_of_ne_zero i hh, orderTop_map_eq_order_of_ne_zero j hh, WithTop.coe_le_coe, WithTop.coe_le_coe]; simp [hh]

theorem mul_mem_V_shift {i j : K →ₐ[k] k⸨X⸩} {u h : K} {α β α' β' o o' : ℤ} (hu : IsRegularOffPair i j u)
    (hi : (i u).orderTop = o) (hj : (j u).orderTop = o') (hh : h ∈ V i j α β)
    (ha : α' = α - o) (hb : β' = β - o') : u * h ∈ V i j α' β' := by
  obtain ⟨h1, h2, h3⟩ := hh
  subst ha hb
  refine ⟨fun P hk p1 p2 => mul_mem (hu P hk p1 p2) (h1 P hk p1 p2), ?_, ?_⟩
  · rw [orderTop_map_mul, hi, show -(α - o) = -α + o by ring]; exact shift h2
  · rw [orderTop_map_mul, hj, show -(β - o') = -β + o' by ring]; exact shift h3

theorem finrank_V_le_succ_vanishing_add_one {i j : K →ₐ[k] k⸨X⸩} (n : ℕ) (β : ℤ) [FiniteDimensional k (V i j (-(n : ℤ)) β)]
    [FiniteDimensional k (V i j (-((n + 1 : ℕ) : ℤ)) β)] :
    finrank k (V i j (-(n : ℤ)) β) ≤ finrank k (V i j (-((n + 1 : ℕ) : ℤ)) β) + 1 := by
  let ψ : K →ₗ[k] k :=
    { toFun := fun h => (i h).coeff (n : ℤ)
      map_add' := by intros; simp
      map_smul' := by
        intro m x
        show (i (m • x)).coeff (n : ℤ) = m * (i x).coeff (n : ℤ)
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C5, HahnSeries.C_mul_eq_smul,
          HahnSeries.coeff_smul, smul_eq_mul] }
  let φ := ψ.comp (V i j (-(n : ℤ)) β).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank k (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self k).le
  have h3 : (LinearMap.ker φ).map (V i j (-(n : ℤ)) β).subtype ≤
      V i j (-((n + 1 : ℕ) : ℤ)) β := by
    rintro _ ⟨⟨x, hx⟩, hk, rfl⟩
    obtain ⟨x1, hX1Mem, hX1Eq⟩ := hx
    have hk' : (i x).coeff (n : ℤ) = 0 := LinearMap.mem_ker.mp hk
    refine ⟨x1, ?_, hX1Eq⟩
    rw [HahnSeries.le_orderTop_iff_forall]
    intro m hm
    have hm' : m < n + 1 := by have := WithTop.coe_lt_coe.mp hm; push_cast at this; omega
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hm') with hmn | hmn
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : m < -(-(n : ℤ)))) hX1Mem)
    · rw [hmn]; exact hk'
  have h4 := Submodule.finrank_mono h3
  have h5 := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (V i j (-(n : ℤ)) β).subtype (fun a b h => Subtype.ext h)
      (LinearMap.ker φ))
  omega

end basic

section main
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {g e : ℕ}
  {i j : K →ₐ[k] k⸨X⸩} {f : K}

structure TwoPointGenusData (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g e : ℕ)
    (i j : K →ₐ[k] k⸨X⸩) (f : K) : Prop where
  hPrinciple : CurveArithmeticPrerequisites
  hg : HasRiemannRochGenus k K g
  hj : ∃ t, (j t).order = 1
  hd : IsZeroPolePair i j e f

theorem TwoPointGenusData.function_ne_zero (S : TwoPointGenusData k K g e i j f) : f ≠ 0 := by
  rintro rfl
  have h := S.hd.2.2.2.1
  rw [map_zero, HahnSeries.order_zero] at h
  have := S.hd.2.2.1
  omega

theorem TwoPointGenusData.orderTop_at_zero (S : TwoPointGenusData k K g e i j f) : (i f).orderTop = ((e : ℤ) : WithTop ℤ) := by
  rw [orderTop_map_eq_order_of_ne_zero i S.function_ne_zero, S.hd.2.2.2.1]

theorem TwoPointGenusData.orderTop_at_pole (S : TwoPointGenusData k K g e i j f) : (j f).orderTop = ((-e : ℤ) : WithTop ℤ) := by
  rw [orderTop_map_eq_order_of_ne_zero j S.function_ne_zero, S.hd.2.2.2.2.1]

theorem TwoPointGenusData.hMemFamily (S : TwoPointGenusData k K g e i j f) (y : k⸨X⸩) :
    y ∈ regularOff2 j ↔ ∃ h, IsRegularAwayFromCenter j h ∧ j h = y :=
  (S.hPrinciple.place_properties k K g j S.hg S.hj).1 y

theorem TwoPointGenusData.regular_off_of_order_top_nonneg (S : TwoPointGenusData k K g e i j f) (h : K) (h2 : IsRegularOffPair i j h)
    (h0 : 0 ≤ (i h).orderTop) : IsRegularAwayFromCenter j h := by
  intro P hk hP
  by_cases hPi : ∃ y ∈ P, (i y).order < 0
  · exact h2 P hk hPi hP
  · simp only [not_exists, not_and, not_lt] at hPi
    refine (S.hPrinciple.place_properties k K g i S.hg S.hd.1).2 P hk hPi h ?_
    by_cases hh : h = 0
    · rw [hh, map_zero, HahnSeries.order_zero]
    · exact le_order_of_le_orderTop i hh (by exact_mod_cast h0)

theorem TwoPointGenusData.orderTop_nonneg_of_regularOff_pole (S : TwoPointGenusData k K g e i j f) {h : K} (hh : IsRegularAwayFromCenter j h) :
    0 ≤ (i h).orderTop := by
  refine hh (ring i) (fun c => orderTop_map_const_nonneg i c) ⟨f, ?_, ?_⟩
  · show 0 ≤ (i f).orderTop
    rw [S.orderTop_at_zero]; exact_mod_cast (Int.natCast_nonneg e)
  · rw [S.hd.2.2.2.2.1]; have := S.hd.2.2.1; omega

theorem TwoPointGenusData.finrank_V_eq_of_principal_shift (S : TwoPointGenusData k K g e i j f) (s : ℕ) {α β α' β' : ℤ}
    (ha : α' = α - s * e) (hb : β' = β + s * e) :
    finrank k (V i j α β) = finrank k (V i j α' β') := by
  have hf := S.function_ne_zero
  have hu : f ^ s ≠ 0 := pow_ne_zero _ hf
  have hinv : (f ^ s)⁻¹ = f⁻¹ ^ s := (inv_pow f s).symm
  have hMapV : (V i j α β).map (LinearMap.mulLeft k (f ^ s)) = V i j α' β' := by
    apply le_antisymm
    · rintro _ ⟨h, hh, rfl⟩
      exact mul_mem_V_shift (regularOffPair_pow S.hd.2.2.2.2.2.1 s) (orderTop_map_pow i S.orderTop_at_zero s) (orderTop_map_pow j S.orderTop_at_pole s) hh
        (by rw [ha]) (by rw [hb]; ring)
    · intro z hz
      refine ⟨(f ^ s)⁻¹ * z, ?_, ?_⟩
      · rw [hinv]
        exact mul_mem_V_shift (regularOffPair_pow S.hd.2.2.2.2.2.2 s) (orderTop_map_pow i (orderTop_map_inv i hf S.orderTop_at_zero) s)
          (orderTop_map_pow j (orderTop_map_inv j hf S.orderTop_at_pole) s) hz (by rw [ha]; ring) (by rw [hb]; ring)
      · show f ^ s * ((f ^ s)⁻¹ * z) = z
        exact mul_inv_cancel_left₀ hu z
  rw [← hMapV]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (LinearMap.mulLeft k (f ^ s))
      (fun x y hxy => mul_right_injective₀ hu hxy) (V i j α β)))

def TwoPointGenusData.I (S : TwoPointGenusData k K g e i j f) (m : ℕ) : Ideal (regularOff2 j) where
  carrier := {y | ∀ h, j h = y.1 → ((m : ℤ) : WithTop ℤ) ≤ (i h).orderTop}
  add_mem' := by
    intro a b ha hb h hh
    obtain ⟨x, -, hx⟩ := (S.hMemFamily a.1).1 a.2
    obtain ⟨y, -, hy⟩ := (S.hMemFamily b.1).1 b.2
    have : h = x + y := inj j (by rw [hh, map_add, hx, hy]; rfl)
    subst this
    exact le_trans (le_min (ha x hx) (hb y hy)) (min_orderTop_le_map_add i x y)
  zero_mem' := by
    intro h hh
    have : h = 0 := inj j (by rw [hh, map_zero]; rfl)
    subst this; simp
  smul_mem' := by
    intro c a ha h hh
    obtain ⟨x, hxo, hx⟩ := (S.hMemFamily c.1).1 c.2
    obtain ⟨y, -, hy⟩ := (S.hMemFamily a.1).1 a.2
    have : h = x * y := inj j (by rw [hh, map_mul, hx, hy]; rfl)
    subst this
    rw [orderTop_map_mul]; exact le_add_of_nonneg_of_le (S.orderTop_nonneg_of_regularOff_pole hxo) (ha y hy)

theorem TwoPointGenusData.finrank_two_point_add_genus_add_colength (S : TwoPointGenusData k K g e i j f) (a d : ℕ)
    (hd' : finrank k (regularOff2 j ⧸ S.I a) + 3 * g ≤ d) :
    finrank k (V i j (-(a : ℤ)) (d : ℤ)) + g + finrank k (regularOff2 j ⧸ S.I a) = d + 1 := by
  have hVProp : ∀ h ∈ V i j (-(a : ℤ)) (d : ℤ), IsRegularAwayFromCenter j h := by
    intro h hh
    refine S.regular_off_of_order_top_nonneg h hh.1 (le_trans ?_ hh.2.1)
    exact_mod_cast (by omega : (0 : ℤ) ≤ -(-(a : ℤ)))
  let ψ : V i j (-(a : ℤ)) (d : ℤ) →ₗ[k] regularOff2 j :=
    { toFun := fun h => ⟨j h.1, (S.hMemFamily _).2 ⟨h.1, hVProp h.1 h.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add j x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by simp [Algebra.smul_def]) }
  have hψ : Function.Injective ψ := fun x y h => Subtype.ext (inj j (congrArg Subtype.val h))
  have hW : ∀ y, y ∈ LinearMap.range ψ ↔ y ∈ S.I a ∧ -(d : ℤ) ≤ y.1.order := by
    intro y
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨⟨h, hh⟩, hy⟩
      have hy' : j h = y.1 := congrArg Subtype.val hy
      refine ⟨fun h' hh' => ?_, ?_⟩
      · have : h' = h := inj j (hh'.trans hy'.symm)
        subst this
        have := hh.2.1
        rwa [neg_neg] at this
      · by_cases h0 : h = 0
        · rw [← hy', h0, map_zero, HahnSeries.order_zero]; omega
        · rw [← hy']; exact le_order_of_le_orderTop j h0 hh.2.2
    · rintro ⟨hI, hYMem⟩
      obtain ⟨h, hoff, hy⟩ := (S.hMemFamily y.1).1 y.2
      refine ⟨⟨h, fun P hk _ h2 => hoff P hk h2, ?_, ?_⟩, Subtype.ext hy⟩
      · rw [neg_neg]; exact hI h hy
      · by_cases h0 : h = 0
        · rw [h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
        · rw [orderTop_map_eq_order_of_ne_zero j h0, hy]; exact_mod_cast hYMem
  have hParamBound := (S.hPrinciple.order_nonpos_and_gap_encard_eq k K g j S.hg S.hj).1
  have hINeBot : S.I a ≠ ⊥ := by
    intro hbot
    have hoff : IsRegularAwayFromCenter j (f ^ a) := S.regular_off_of_order_top_nonneg _ (regularOffPair_pow S.hd.2.2.2.2.2.1 a)
      (by rw [orderTop_map_pow i S.orderTop_at_zero]; exact_mod_cast (by positivity : (0 : ℤ) ≤ a * e))
    have hmem : (⟨j (f ^ a), (S.hMemFamily _).2 ⟨_, hoff, rfl⟩⟩ : regularOff2 j) ∈ S.I a := by
      intro h hh
      rw [inj j hh, orderTop_map_pow i S.orderTop_at_zero]
      have := S.hd.2.2.1
      exact_mod_cast (by nlinarith : (a : ℤ) ≤ a * e)
    rw [hbot, Ideal.mem_bot] at hmem
    have h0 : j (f ^ a) = 0 := congrArg Subtype.val hmem
    exact pow_ne_zero a S.function_ne_zero ((map_eq_zero_iff j (inj j)).1 h0)
  have key := S.hPrinciple.hCurve3 k g d (regularOff2 j) (S.I a) (LinearMap.range ψ) hParamBound hINeBot hW hd'
  rw [LinearMap.finrank_range_of_inj hψ] at key
  exact key

theorem TwoPointGenusData.finrank_quotient_eq_vanishing_order (S : TwoPointGenusData k K g e i j f) (a : ℕ) :
    finrank k (regularOff2 j ⧸ S.I a) = a := by
  have he : 0 < e := S.hd.2.2.1
  obtain ⟨M, hM⟩ : ∃ M, M = a * e := ⟨_, rfl⟩
  have haM : a ≤ M := hM ▸ Nat.le_mul_of_pos_right a he
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, c = fun n => finrank k (regularOff2 j ⧸ S.I n) := ⟨_, rfl⟩
  have hFinrankEq : ∀ n, finrank k (regularOff2 j ⧸ S.I n) = c n := fun n => by rw [hc]
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * g + ∑ n ∈ Finset.range (M + 1), c n := ⟨_, rfl⟩
  have hcd : ∀ n ≤ M, c n + 3 * g ≤ d := fun n hn => by
    have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : n < M + 1))
    omega
  have c0 : c 0 = 0 := by
    have : S.I 0 = ⊤ := by
      rw [eq_top_iff]; intro y _ h hh
      obtain ⟨x, hx, hxy⟩ := (S.hMemFamily y.1).1 y.2
      rw [inj j (hh.trans hxy.symm)]
      exact_mod_cast S.orderTop_nonneg_of_regularOff_pole hx
    rw [← hFinrankEq, this]
    exact finrank_zero_of_subsingleton
  have E : ∀ n ≤ M, finrank k (V i j (-(n : ℤ)) ((d + M : ℕ) : ℤ)) + g + c n = d + M + 1 :=
    fun n hn => by rw [← hFinrankEq]; exact S.finrank_two_point_add_genus_add_colength n (d + M) (by rw [hFinrankEq]; have := hcd n hn; omega)
  have hVZero := S.finrank_two_point_add_genus_add_colength 0 d (by rw [hFinrankEq, c0]; have := hcd 0 (Nat.zero_le _); omega)
  rw [hFinrankEq, c0] at hVZero
  have hFinrankZero : finrank k (V i j (-((0 : ℕ) : ℤ)) (d : ℤ)) =
      finrank k (V i j (-(M : ℤ)) ((d + M : ℕ) : ℤ)) :=
    S.finrank_V_eq_of_principal_shift a (by rw [hM]; push_cast; ring) (by rw [hM]; push_cast; ring)
  have hCM : c M = M := by have := E M le_rfl; omega
  have step : ∀ n < M, c (n + 1) ≤ c n + 1 := by
    intro n hn
    have h1 := E n hn.le
    have h2 := E (n + 1) hn
    have := hcd n hn.le
    have := hcd (n + 1) hn
    have : FiniteDimensional k (V i j (-(n : ℤ)) ((d + M : ℕ) : ℤ)) :=
      Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional k (V i j (-((n + 1 : ℕ) : ℤ)) ((d + M : ℕ) : ℤ)) :=
      Module.finite_of_finrank_pos (by omega)
    have := finrank_V_le_succ_vanishing_add_one (i := i) (j := j) n ((d + M : ℕ) : ℤ)
    omega
  have up : ∀ n, n ≤ M → c n ≤ n := by
    intro n
    induction n with
    | zero => intro; omega
    | succ n ih => intro h; have := step n (by omega); have := ih (by omega); omega
  have down : ∀ m, a + m ≤ M → c (a + m) ≤ c a + m := by
    intro m
    induction m with
    | zero => intro; simp
    | succ m ih =>
      intro h; have := step (a + m) (by omega); have := ih (by omega)
      rw [← add_assoc]; omega
  have h1 := down (M - a) (by omega)
  rw [Nat.add_sub_cancel' haM, hCM] at h1
  have h2 := up a haM
  rw [hFinrankEq]; omega

end main

end two_point_dimension_from_inputs

theorem two_point_dimension_from_inputs : TwoPlaceRiemannRochReduction := by
  intro hPrinciple k K _ _ _ _ g j hg hj i e f hd α
  have S : two_point_dimension_from_inputs.TwoPointGenusData k K g e i j f := ⟨hPrinciple, hg, hj, hd⟩
  have he : 0 < e := hd.2.2.1
  have hs : α ≤ (α.toNat : ℤ) := Int.self_le_toNat α
  have hToNatLe : (α.toNat : ℤ) ≤ α.toNat * e :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast he)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = α.toNat * e - α := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  filter_upwards [Filter.eventually_ge_atTop ((a : ℤ) + 3 * g)] with β hβ W hW
  rw [two_point_dimension_from_inputs.eq_two_point_space_of_mem_iff W hW]
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, (d : ℤ) = β + α.toNat * e := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have h1 : finrank k (two_point_dimension_from_inputs.V i j α β) =
      finrank k (two_point_dimension_from_inputs.V i j (-(a : ℤ)) (d : ℤ)) :=
    S.finrank_V_eq_of_principal_shift α.toNat (by rw [ha]; ring) hd'
  have h2 := S.finrank_two_point_add_genus_add_colength a d (by rw [S.finrank_quotient_eq_vanishing_order a]; omega)
  rw [S.finrank_quotient_eq_vanishing_order a] at h2
  have hpos : 0 < finrank k (two_point_dimension_from_inputs.V i j α β) := by omega
  refine ⟨Module.finite_of_finrank_pos hpos, ?_⟩
  generalize (α.toNat : ℤ) * e = T at *
  omega

end ArithmeticCore.MilnorWood2.Algebra3
