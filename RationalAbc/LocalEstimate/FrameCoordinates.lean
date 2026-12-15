import RationalAbc.LocalEstimate.FrameShears
import Mathlib.Data.ZMod.Basic

/-!
# Coordinates for finite changes of basis

Selected prerequisites of P.M91774 and P.M00706. The digit at index i
depends on reduction modulo p^(i+1). An initial segment of coordinates
large enough to contain all moved vectors and their images is eventually
preserved, with every later basis vector fixed.
-/

noncomputable section
open Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid

-- P.M07926:19,22–25,56–57,62–68. Combine the private and public cast identities.
section Digits
variable (p : ℕ)
def residueDigit (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
variable {p} [Fact p.Prime]
theorem residueAt_castHom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    residueAt p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [residueAt, ZMod.natCast_val, ZMod.castHom_apply]
theorem residueAt_eq_iff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    residueAt p j x = residueAt p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [residueAt_castHom h, residueAt_castHom h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← residueAt_castHom h, residueAt, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
end Digits

-- P.M07926:157–168
def finiteBasisChanges.SupportedBelow {R : Type} [CommRing R] (g : finiteBasisChanges R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem finiteBasisChanges.eventually_supportedBelow {R : Type} [CommRing R] (g : finiteBasisChanges R) : ∀ᶠ n in atTop, finiteBasisChanges.SupportedBelow g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n hNle hT
  refine ⟨fun l hl => hN l (hNle.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with hsmall | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hsmall, hk⟩)).trans_lt hT
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl

variable {p m : ℕ}

-- P.M60767:21
abbrev frameVector (g : BlockFrame p m) (l : ℕ) : BlockVector p m := g.1 (basisVector l)

-- P.M30832:28–32
def framePrefix (g : BlockFrame p m) {d : ℕ} (j : Fin d → ℕ) : BlockSubmodule p m := ⨆ l : Fin d, levelSpan (frameVector g l) (j l)

def frameTail (g : BlockFrame p m) (d : ℕ) : BlockSubmodule p m := Submodule.span _ (frameVector g '' Set.Ici d)

def frameHyperplane (g : BlockFrame p m) (l : ℕ) : BlockSubmodule p m := Submodule.span _ (frameVector g '' {l}ᶜ)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
