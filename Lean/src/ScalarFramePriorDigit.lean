import ScalarFramePriorLabel
import ScalarFramePriorTrack
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable {I : Type} [Fintype I] {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}

structure DigitLabel (v : FinPlace K) (κ t : ℝ) (A : Env X) where
  sector : Sector
  x : X → 𝓞 K
  typed : A.Typed sector x
  a : X → 𝓞 K
  tag : A.Typed sector a
  fixed : ∀ (σ : Gal(K/ℚ)) y, σ • a y = a y
  close : ∀ y, x y - a y ≠ 0 → log v.resPrime.val ≤ -log (v.abv (x y - a y : 𝓞 K))
  n : ℕ
  band : Fin n → Band
  cover : ∀ r : ℝ, 0 < r → ∃ (i : Fin n) (m : ℤ), (v.resPrime.val : ℝ)^m * r ∈ band i
  low : ∀ i, t * (band i).hi ≤ κ * log v.resPrime.val

namespace DigitLabel
variable (g : DigitLabel v κ t A)

def windows := ∑ i, mark g.typed (g.band i) t
def value (x : X) := modO v.resPrime.val (g.a x)

theorem seen [IsGalois ℚ K] [Profiles] (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hs : W.Sees (g.windows.read L) z) : W.At (up t) (fun i w => g.value (z i w)) := by
  rw [windows,Test.read_sum,World.sees_finset_sup] at hs
  exact one_label lower hk hu hs.1 g.typed g.tag g.fixed g.close ht g.cover g.low
    (fun j => mark_seen g.typed (hs.2 j (mem_univ _)))

variable (f : I → DigitLabel v κ t (A.prod N))
def all := ∑ i, (f i).windows

theorem decode [IsGalois ℚ K] [Profiles] (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hi : ∀ x y, (∀ j, (f j).value x = (f j).value y) → x.2 = y.2)
    {u : W.Val (fun _ => X × Y)} (hs : W.Sees ((all f).read L) u) :
    W.At (up t) (fun i w => (u i w).2) := by
  rw [all,Test.read_sum,World.sees_finset_sup] at hs
  have h : W.At (up t) (fun i w j => (f j).value (u i w)) :=
    World.at_pi.mpr fun j => (f j).seen lower hk hu ht (hs.2 j (mem_univ _))
  exact h.of_factors (.of_forall fun i w z he => hi _ _ (congrFun he))
end DigitLabel

end
end Erdos137.Scalar.Frame.Cold.Prior
