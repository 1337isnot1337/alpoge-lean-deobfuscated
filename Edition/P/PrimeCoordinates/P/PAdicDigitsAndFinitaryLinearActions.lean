/- Reading edition
Studies p-adic digits and reductions in ZMod pⁿ, showing they are homomorphic, bijective
and balanced. Builds actions of finitary linear groups by renamings and proves
nondegeneracy of linear forms with independent reductions.
-/

module

public import P.Analytic.S.SevenModuleAggregateImport

import P.PrimeCoordinates.C.CoordinateLinearActionsOnPoints

import P.PrimeCoordinates.R.ResidueEndomorphismReduction

import P.PrimeCoordinates.A.AdmissibleRowOperationInduction

@[expose] public section

open Filter

open scoped BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

section Digits

variable (p : ℕ)

def reduce2 (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

def slotCompression (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)

def down3 (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))

def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))

variable {p} [Fact p.Prime]

private def residueHom (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem digit_zero_eq_residueHom {n : ℕ} (x : ZMod (p ^ (n + 1))) : slotCompression p 0 x = residueHom p n x := by
  rw [slotCompression, residueHom, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem reduce_eq_castHom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    reduce2 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [reduce2, ZMod.natCast_val, ZMod.castHom_apply]

theorem reduce_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reduce2 p j (x + y) = reduce2 p j x + reduce2 p j y := by simp only [reduce_eq_castHom h, map_add]

theorem reduce_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reduce2 p j (x * y) = reduce2 p j x * reduce2 p j y := by simp only [reduce_eq_castHom h, map_mul]

theorem reduce_self {n : ℕ} (x : ZMod (p ^ n)) : reduce2 p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem reduce_reduce {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    reduce2 p i (reduce2 p j x) = reduce2 p i x := by
  simp only [reduce_eq_castHom, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem reduce_eq_iff_pow_dvd_sub {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reduce2 p j x = reduce2 p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [reduce_eq_castHom h, reduce_eq_castHom h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem isUnit_reduce {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (reduce2 p j x) := by rw [reduce_eq_castHom h]; exact hx.map _

theorem isUnit_iff_digit_zero_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ slotCompression p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, slotCompression, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem digit_reduce {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    slotCompression p i (reduce2 p j x) = slotCompression p i x := by
  simp only [slotCompression, reduce2, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem digit_down (i j : ℕ) (x : ZMod (p ^ (j + 1))) : slotCompression p i (down3 p j x) = slotCompression p (i + 1) x := by
  rw [slotCompression, slotCompression, down3, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem digit_zero_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    slotCompression p 0 (x + y) = slotCompression p 0 x + slotCompression p 0 y := by simp [slotCompression]

theorem digit_zero_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    slotCompression p 0 (x * y) = slotCompression p 0 x * slotCompression p 0 y := by simp [slotCompression]

private theorem is_balanced_map_comp_equiv {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : isBalancedMap f) : isBalancedMap (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem balanced_reduce {j n : ℕ} (h : j ≤ n) : isBalancedMap (reduce2 p j : ZMod (p ^ n) → _) := by
  rw [show (reduce2 p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (reduce_eq_castHom h)]
  exact uniform_fibers_surjective_add_hom _ (ZMod.ringHom_surjective _)

theorem digits_bijective (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => slotCompression p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [slotCompression, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem balanced_digit {i n : ℕ} (h : i < n) : isBalancedMap (slotCompression p i : ZMod (p ^ n) → _) :=
  is_balanced_map_comp_equiv (Equiv.ofBijective _ (digits_bijective (p := p) n))
    (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem balanced_down (j : ℕ) : isBalancedMap (down3 p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (slotCompression p 0 x, down3 p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (digits_bijective (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← digit_down] using congrArg (slotCompression p i) h1
  exact is_balanced_map_comp_equiv (Equiv.ofBijective _ hb)
    (uniform_fibers_surjective_add_hom (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem prime_neZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] prime_neZero

private theorem slot_compression_nat_cast {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    slotCompression p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [slotCompression, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem down_natCast_add_mul (j r h : ℕ) :
    down3 p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [down3, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem digit_zero_down_bijective (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (slotCompression p 0 x, down3 p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun digits ↦ ⟨((digits.1.val + p * digits.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [down_natCast_add_mul, slot_compression_nat_cast (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt digits.1)]
  simp

theorem exists_down_add_carry (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down3 p j (x + y) = down3 p j x + down3 p j y + κ (slotCompression p 0 x) (slotCompression p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, down_natCast_add_mul]
  simp only [slotCompression, down3, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem exists_down_mul_carry (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    down3 p j (β * x) = reduce2 p j β * down3 p j x + κ (slotCompression p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have hBetaMulExpand : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [hBetaMulExpand, down_natCast_add_mul]
  simp only [slotCompression, down3, reduce2, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem down_and_digit_zero_add_up (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    down3 p j (x + up p j y) = down3 p j x + y ∧ slotCompression p 0 (x + up p j y) = slotCompression p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, down_natCast_add_mul, slot_compression_nat_cast (Nat.succ_pos j)]
  simp [down3, slotCompression]

theorem up_reduce_eq_mul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (reduce2 p j x) = p * x := by
  rw [up, reduce2, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem exists_digit_sum_mul_carry {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      slotCompression p i (∑ α, a α * x α) = ∑ α, slotCompression p 0 (a α) * slotCompression p i (x α) + κ fun α => reduce2 p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, slot_compression_nat_cast hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [reduce2, slotCompression, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

end Digits

section Approximation3

def finitaryLinearGroup (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _

def finitaryLinearGroup.Support2 {R : Type} [CommRing R] (g : finitaryLinearGroup R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n

theorem finitaryLinearGroup.eventually_supportedOn {R : Type} [CommRing R] (g : finitaryLinearGroup R) : ∀ᶠ n in atTop, finitaryLinearGroup.Support2 g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with hCase | hCase
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 hCase))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l hCase] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def tripleForm (a : ℕ →₀ ZMod q) : SampleDomain → ZMod q := fun ω => a.sum fun l c => c * coord2 q (ι l) ω

def initialCoordSet (n : ℕ) : Finset CoordSlot := (Finset.range n).image fun l => digitIndex q (ι l)

private theorem tripleForm_eq_ev (a : ℕ →₀ ZMod q) (ω : SampleDomain) : tripleForm q ι a ω = FinsuppEvaluation.ev q ι ω a := by
  simp [tripleForm, FinsuppEvaluation.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem renaming_of_supportedOn (hq : 2 ≤ q) {g : finitaryLinearGroup (ZMod q)} {n : ℕ} (h : finitaryLinearGroup.Support2 g n) :
    Renaming (FinsuppEvaluation.act2 ι hq g.1) (initialCoordSet q ι n) :=
  FinsuppEvaluation.renaming_of_ev_and_basis_support ι hq (FinsuppEvaluation.ev_arithmeticAction_symm ι hq g.1)
    (fun ω _ hn => FinsuppEvaluation.arithmeticAction_symm_off_digits ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem exists_linear_coord_action : ∃ ρ : finitaryLinearGroup (ZMod q) →* RenamingGroup, 2 ≤ q → ∀ g,
    (∀ a, rename2 (ρ g) (tripleForm q ι a) = tripleForm q ι (g.1 a)) ∧
    ∀ n, finitaryLinearGroup.Support2 g n → Renaming (ρ g).1 (initialCoordSet q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨FinsuppEvaluation.act2 ι hq g.1, (finitaryLinearGroup.eventually_supportedOn g).exists.elim fun _ hn =>
      ⟨_, renaming_of_supportedOn q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => renaming_of_supportedOn q ι hq hn⟩⟩
    change tripleForm q ι a ((FinsuppEvaluation.act2 ι hq g.1).symm ω) = _
    rw [tripleForm_eq_ev, tripleForm_eq_ev]
    exact FinsuppEvaluation.ev_arithmeticAction_symm ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def rho2 : finitaryLinearGroup (ZMod q) →* RenamingGroup := (exists_linear_coord_action q ι).choose

variable {q}

theorem rho_apply_linear_form (hq : 2 ≤ q) (g : finitaryLinearGroup (ZMod q)) (a) :
    rename2 (rho2 q ι g) (tripleForm q ι a) = tripleForm q ι (g.1 a) :=
  (Classical.choose_spec (exists_linear_coord_action q ι) hq g).1 a

theorem rho_renaming_of_supportedOn (hq : 2 ≤ q) {g : finitaryLinearGroup (ZMod q)} {n} (h : finitaryLinearGroup.Support2 g n) :
    Renaming (rho2 q ι g).1 (initialCoordSet q ι n) :=
  (Classical.choose_spec (exists_linear_coord_action q ι) hq g).2 n h

theorem linear_form_single_one (l : ℕ) : tripleForm q ι (Finsupp.single l 1) = coord2 q (ι l) :=
  funext fun _ => by simp [tripleForm]

theorem linear_form_add (a b) : tripleForm q ι (a + b) = fun ω => tripleForm q ι a ω + tripleForm q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem linear_form_smul (c : ZMod q) (a) : tripleForm q ι (c • a) = fun ω => c * tripleForm q ι a ω :=
  funext fun _ => by simp [tripleForm, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem linear_form_dependsOn_initial {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (tripleForm q ι a) (initialCoordSet q ι n : Set CoordSlot) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [coord2, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem initial_coords_is_copySupport (hq : 2 ≤ q) (n : ℕ) :
    (SignedDigitExpansion.copySupport (initialCoordSet q ι n)).Is fun ω (l : Fin n) => coord2 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, SignedDigitExpansion.coord3, ConfigPartition.move, Setoid.comap_rel, AuxiliaryTheory.agreeOn, Setoid.ker_def]
  simp only [SignedDigitExpansion.copySupport, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (FinsuppEvaluation.coord_eq_iff hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (FinsuppEvaluation.coord_eq_iff hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem rho_renaming_of_finite_support (hq : 2 ≤ q) {g : finitaryLinearGroup (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (rho2 q ι g).1 (s.image (fun l => digitIndex q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => digitIndex q (ι l)) := by
  have homogeneousEvaluation : ∀ ω a, FinsuppEvaluation.ev q ι ((rho2 q ι g).val.symm ω) a =
      FinsuppEvaluation.ev q ι ω (g.val a) := fun ω a => by
    simpa [FinsuppEvaluation.ev, tripleForm, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (rho_apply_linear_form ι hq g a) ω
  have hInvFixesOutside : ∀ ω (n : CoordSlot), (∀ l, digitIndex q (ι l) ≠ n) → (rho2 q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((rho_renaming_of_supportedOn ι hq hN).1 ((rho2 q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine FinsuppEvaluation.renaming_of_ev_and_basis_support ι hq homogeneousEvaluation hInvFixesOutside
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def reduceCoeffs (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (slotCompression p 0) (by simp [slotCompression])

private theorem dvd_of_digit_zero_eq_zero {x : ZMod (p ^ (n + 1))} (h : slotCompression p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [slotCompression, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def valuationData (p n : ℕ) [Fact p.Prime] : FinsuppEvaluation.NilpotentSectionData (residueHom p n) where
  sec c := c.val
  sec_zero := by simp
  sec_one := by rw [ZMod.val_one, Nat.cast_one]
  mapSection c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := dvd_of_digit_zero_eq_zero ((digit_zero_eq_residueHom x).trans h)

private theorem reduceCoeffs_eq_frobeniusLift (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduceCoeffs a = FinsuppEvaluation.mapFinsuppCoefficients (residueHom p n) a :=
  Finsupp.ext fun k => by
    simp only [reduceCoeffs, FinsuppEvaluation.mapFinsuppCoefficients, Finsupp.mapRange_apply]; exact digit_zero_eq_residueHom _

theorem exists_surjective_group_reduction : ∃ b : finitaryLinearGroup (ZMod (p ^ (n + 1))) →* finitaryLinearGroup (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceCoeffs a) = reduceCoeffs (g.1 a)) ∧ ∀ h m, finitaryLinearGroup.Support2 h m → ∃ g, b g = h ∧ finitaryLinearGroup.Support2 g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      FinsuppEvaluation.reduceEquiv (residueHom p n) g (FinsuppEvaluation.mapFinsuppCoefficients (residueHom p n) a) =
        FinsuppEvaluation.mapFinsuppCoefficients (residueHom p n) (g a) := FinsuppEvaluation.reduceEnd_frobeniusLift _ _ a
  have hEquivAux {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (FinsuppEvaluation.mapFinsuppCoefficients (residueHom p n) a) = e' (FinsuppEvaluation.mapFinsuppCoefficients (residueHom p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (valuationData p n).frobeniusLift_lift z]; exact h _
  let b : finitaryLinearGroup (ZMod (p ^ (n + 1))) →* finitaryLinearGroup (ZMod p) :=
    { toFun := fun g => ⟨FinsuppEvaluation.reduceEquiv (residueHom p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, FinsuppEvaluation.frobeniusLift_single, map_one] at this⟩
      map_one' := Subtype.ext (hEquivAux fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (hEquivAux fun a => by
        show FinsuppEvaluation.reduceEquiv _ (g.1 * g'.1) _ = FinsuppEvaluation.reduceEquiv _ g.1 (FinsuppEvaluation.reduceEquiv _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, finitaryLinearGroup.Support2 h m → ∃ g, b g = h ∧ finitaryLinearGroup.Support2 g m := by
    intro h m hm
    obtain ⟨g, hg, hWitness⟩ := (valuationData p n).exists_differential_equiv_rat h.1 (fun k => if k < m then
      (valuationData p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (valuationData p n).frobeniusLift_lift _
        · rw [FinsuppEvaluation.frobeniusLift_single, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [hWitness, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [hWitness]; simp only [hl, ↓reduceIte]; exact ((valuationData p n).support_lift_subset _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [reduceCoeffs_eq_frobeniusLift, reduceCoeffs_eq_frobeniusLift]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (finitaryLinearGroup.eventually_supportedOn h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem exists_uniform_realization {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceCoeffs (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : finitaryLinearGroup (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', homogeneousEvaluation, hh⟩ := FinsuppEvaluation.exists_finitary_equiv_of_independent (fun l => reduceCoeffs (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (valuationData p n).lift (h' (Finsupp.single k 1))
  have hWitness : ∀ k, FinsuppEvaluation.mapFinsuppCoefficients (residueHom p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← reduceCoeffs_eq_frobeniusLift, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, FinsuppEvaluation.NilpotentSectionData.frobeniusLift_lift]
  obtain ⟨g, -, hg⟩ := FinsuppEvaluation.NilpotentSectionData.exists_differential_equiv_rat (valuationData p n) h' v hWitness
  have hEventuallyAvoidRange : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (homogeneousEvaluation.and hEventuallyAvoidRange).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, FinsuppEvaluation.NilpotentSectionData.lift_basis]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem nondegenerate_of_extendable (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : finitaryLinearGroup (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    Uniform2 fun ω α => tripleForm q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert Uniform2.rename2 (nondegenerate_coord_family (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (rho2 q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← rho_apply_linear_form ι hq, linear_form_single_one]
  simp

theorem nondegenerate_of_independent_mod_p {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceCoeffs (a i)) : Uniform2 fun ω α => tripleForm _ ι (a α) ω :=
  nondegenerate_of_extendable ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (exists_uniform_realization _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem nondegenerate_of_linearIndependent {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : Uniform2 fun ω α => tripleForm p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine nondegenerate_of_extendable ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, homogeneousEvaluation, hh⟩ := FinsuppEvaluation.exists_finitary_equiv_of_independent (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, homogeneousEvaluation⟩, hh⟩

theorem matrix_induction_of_block_zero_mod_p {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, slotCompression p 0 (g l l') = 0) : P g := by
  have hNonunitIffDigitZero (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ slotCompression p 0 x = 0 := by rw [isUnit_iff_digit_zero_ne_zero, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, hNonunitIffDigitZero] at ha hb ⊢
    rw [digit_zero_add, ha, hb, add_zero]
  refine FinsuppEvaluation.HasLabelSymmetry.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (hNonunitIffDigitZero _).2 (hs l hl l' hl')
  have iter : ∀ w : ZMod (p ^ (n + 1)), (∀ g, P g → P (g.updateRow l (g l + w • g l'))) →
      ∀ (k : ℕ) g, P g → P (g.updateRow l (g l + ((k : ZMod (p ^ (n + 1))) * w) • g l')) := by
    intro w hw k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      convert hw _ (ih g hg) using 1
      ext i j
      by_cases hi : i = l
      · subst hi; simp [Matrix.updateRow_apply, Ne.symm hc.1]; ring
      · simp [Matrix.updateRow_apply, hi]
  by_cases hDegreeSplit2 : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := dvd_of_digit_zero_eq_zero ((hNonunitIffDigitZero c).1 (hc.2 hDegreeSplit2.1 hDegreeSplit2.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end Approximation3

def projectiveForm {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def projectiveCompanion {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def shearEquiv4 {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem nondegenerate_shear {p q : ℕ} [NeZero q] {E₁ E₂ : SampleDomain → ZMod q} (h : Uniform2 (pair2 E₁ E₂))
    (s : OnePoint (ZMod p)) :
    Uniform2 (pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) ∧
      determinedBy (pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) (pair2 E₁ E₂) ∧
      determinedBy (pair2 E₁ E₂) (pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) := by
  rw [show pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s) = fun ω => shearEquiv4 s (pair2 E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨Locality.nondegenerate_comp_equiv h _, fun _ _ => congrArg _,
    fun _ _ hω => (shearEquiv4 s).injective hω⟩

end AuxiliaryTheory.PrimeCoordinates
