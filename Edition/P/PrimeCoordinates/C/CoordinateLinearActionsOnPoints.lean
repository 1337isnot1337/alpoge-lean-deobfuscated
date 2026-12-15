/- Reading edition
Defines evaluation of points on digit coordinates and pulls back invertible linear maps on
finitely supported vectors over ZMod q to a group action by permutations of points, with
renaming criteria.
-/

module

public import P.Analytic.S.SevenModuleAggregateImport

@[expose] public section

open Finsupp

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem size_digitIndex (hq : 2 ≤ q) (l : ℕ) : SizedIndex.size (digitIndex q l) = q := by
  simp [digitIndex, SizedIndex.size]; omega

theorem digitIndex_injective_iff {l l' : ℕ} : digitIndex q l = digitIndex q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem coord_eq_iff (hq : 2 ≤ q) {l : ℕ} {ω ω' : SampleDomain} :
    coord2 q l ω = coord2 q l ω' ↔ ω (digitIndex q l) = ω' (digitIndex q l) := by
  have h (ω : SampleDomain) : (ω (digitIndex q l) : ℕ) < q := (ω (digitIndex q l)).isLt.trans_eq (size_digitIndex hq l)
  simp only [coord2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev (ω : SampleDomain) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q :=
  linearCombination (ZMod q) fun l => coord2 q (ι l) ω

theorem ev_single_eq (ω : SampleDomain) (l : ℕ) : ev q ι ω (single l 1) = coord2 q (ι l) ω := by simp [ev]

theorem ev_eq_of_truncate_eq {ω ω' : SampleDomain} {a : ℕ →₀ ZMod q}
    (h : ∀ l ∈ a.support, ω (digitIndex q (ι l)) = ω' (digitIndex q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl => by simp only [coord2, h l hl]

open Classical in
def replaceCoordinates (ω : SampleDomain) (x : ℕ → ZMod q) : SampleDomain := fun n =>
  if h : ∃ l, digitIndex q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem slice_apply_off_digits (ω : SampleDomain) (x : ℕ → ZMod q) {n : CoordSlot} (h : ∀ l, digitIndex q (ι l) ≠ n) :
    replaceCoordinates ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem coord_slice (hq : 2 ≤ q) (ω : SampleDomain) (x : ℕ → ZMod q) (l : ℕ) :
    coord2 q (ι l) (replaceCoordinates ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', digitIndex q (ι l') = digitIndex q (ι l) := ⟨l, rfl⟩
  simp only [coord2, replaceCoordinates, dite_eq_left e, ι.injective (digitIndex_injective_iff.1 e.choose_spec), Fin.val_ofNat,
    size_digitIndex hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem point_ext_coords_and_complement (hq : 2 ≤ q) {ω ω' : SampleDomain} (h : ∀ l, coord2 q (ι l) ω = coord2 q (ι l) ω')
    (h' : ∀ n, (∀ l, digitIndex q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n => by
  by_cases e : ∃ l, digitIndex q (ι l) = n
  exacts [e.choose_spec ▸ (coord_eq_iff hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : SampleDomain) : SampleDomain :=
  replaceCoordinates ι ω fun l => ev q ι ω (f (single l 1))

theorem ev_pull (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : SampleDomain) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simp [ev, pull, coord_slice ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem pull_one (hq : 2 ≤ q) (ω : SampleDomain) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  point_ext_coords_and_complement ι hq (fun l => by rw [← ev_single_eq, ev_pull ι hq, Module.End.one_apply, ev_single_eq])
    fun n hn => slice_apply_off_digits ι ω _ hn

theorem pull_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : SampleDomain) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  point_ext_coords_and_complement ι hq (fun l => by simp only [← ev_single_eq, ev_pull ι hq, Module.End.mul_apply])
    fun n hn => by simp only [pull, slice_apply_off_digits ι _ _ hn]

def act2 (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm SampleDomain where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_one ι hq ω
      right_inv ω := by
        rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_one ι hq ω }
  map_one' := Equiv.ext (pull_one ι hq)
  map_mul' g h := Equiv.ext (pull_mul ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem ev_arithmeticAction_symm (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : SampleDomain)
    (a : ℕ →₀ ZMod q) : ev q ι ((act2 ι hq g).symm ω) a = ev q ι ω (g a) := ev_pull ι hq _ ω a

theorem arithmeticAction_symm_off_digits (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : SampleDomain) {n : CoordSlot}
    (h : ∀ l, digitIndex q (ι l) ≠ n) : (act2 ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from slice_apply_off_digits ι ω _ h

theorem renaming_of_ev_and_basis_support (hq : 2 ≤ q) {π : Equiv.Perm SampleDomain} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (forms2 : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, digitIndex q (ι l) ≠ n) → π.symm ω n = ω n) {T : Finset ℕ}
    (eventually_low_gap_top : ∀ l ∉ T, g (single l 1) = single l 1)
    (controlled_approx_of_same_point : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => digitIndex q (ι l)) := by
  classical
  set I := T.image fun l => digitIndex q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn => by
    by_cases hl : ∃ l, digitIndex q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (coord_eq_iff hq).1 ?_
      rw [← ev_single_eq, ← ev_single_eq, forms2, eventually_low_gap_top l fun h => hn (Finset.mem_image_of_mem _ h)]
    · exact other μ n fun l h => hl ⟨l, h⟩
  refine ⟨fun ω => Setoid.ker_def.2 (funext fun n => by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h => ?_⟩
  rw [AuxiliaryTheory.agreeOn, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let mixedCoords : SampleDomain := fun n => if n ∈ I then π ω' n else π ω n
  have hSymmMixedEqOmega : π.symm mixedCoords = ω := funext fun n => by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine (coord_eq_iff hq).1 ?_
      rw [← ev_single_eq, forms2, ev_eq_of_truncate_eq (ω' := π ω') ι fun k hk => ?_, ← forms2, ev_single_eq,
        Equiv.symm_apply_apply]
      · unfold coord2; rw [h _ hn]
      · have hIndexMemI : digitIndex q (ι k) ∈ I := Finset.mem_image_of_mem _ (controlled_approx_of_same_point l hl hk)
        simp only [mixedCoords, hIndexMemI, ↓reduceIte]
    · rw [hoff mixedCoords n hn]; simpa [mixedCoords, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [mixedCoords, hm] using
    (congrFun (show mixedCoords = π ω by rw [← hSymmMixedEqOmega, Equiv.apply_symm_apply]) m).symm

end AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation
