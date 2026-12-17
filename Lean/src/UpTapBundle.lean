import UpTapRecover
import NeutralTile
import GeomTariff
/- Arbitrary finite blocks. The clearing and read conventions agree
   with OpenAI math d8a83e95, NeutralSubstitution/Star (Apache-2.0). -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

variable {X : Type} {A : Env X}
structure Bundle (K I : Type) [Field K] [NumberField K] {X : Type} (A : Env X) where
  cut : Cut
  y : X → I → 𝓞 K
  typed : A.Typed cut.I y
  top : ℝ
  pos : 0 ≤ top

namespace Bundle
variable (Y : Bundle K I A)

def arg (i : I) : Tap K A where
  cut := Y.cut
  x a := Y.y a i
  typed := Y.typed.post (fun z => z i)
  m := 0

def taps (d : ℝ) : Test K A := ∑ i, Test.tap (Y.arg i) (Y.top - d)

def win (σ : Gal(K/ℚ)) (x : I → K) (τ : ℝ) (hτ : 0 ≤ τ) : Win K A where
  cut := Y.cut
  x a := ∑ i, (clear x).num i * (σ • Y.y a i)
  typed := Y.typed.post (fun z => ∑ i, (clear x).num i * (σ • z i))
  d := (clear x).d
  ne := (clear x).ne
  tau := τ
  nonneg := hτ

theorem win_value (σ : Gal(K/ℚ)) (x : I → K) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.win σ x τ hτ).x a : K) / (Y.win σ x τ hτ).d =
      ∑ i, x i * (σ • Y.y a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [win,Cleared.eqn,mul_assoc]
  · exact_mod_cast (Y.win σ x τ hτ).ne

variable [Finite X] [Nonempty X]
def values (a : W.Val (fun _ => X)) (k : I) : W.Val (fun _ => 𝓞 K) :=
  fun j ω => Y.y (a j ω) k

theorem tapped {a : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) a) (d : ℝ) :
    W.Sees ((Y.taps d).read L) a ↔
      ∀ k, W.HasTapMod Y.cut (Y.top - d) 0 (Y.values a k) := by
  simp only [taps,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    ha,true_and,Finset.mem_univ,forall_true_left]
  rfl

variable {J : Type} [Fintype J]
  (D' : Gal(K/ℚ) → J → Band) (M : Gal(K/ℚ) → J → Matrix I I K)
  (τ : Gal(K/ℚ) → J → ℝ) (hτ : ∀ σ j, 0 ≤ τ σ j)

def tests (t : ℝ) := ∑ σ, ∑ j, ∑ i,
  Test.win (Y.win σ (M σ j i) (τ σ j) (hτ σ j)) (D' σ j) t

theorem seen {a : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) a) (t : ℝ) :
    W.Sees ((Y.tests D' M τ hτ t).read L) a ↔
      ∀ σ j i, realizes W Y.cut (D' σ j) t (M σ j i) (σ • Y.values a) := by
  simp only [tests,Test.read_sum,World.sees_finset_sup,Test.read_win,Win.sees_read,ha,
    true_and,Finset.mem_univ,forall_true_left]
  rfl

theorem covered [DecidableEq I] {L : ScaledModel v 0} [L.WindowLaws]
    (h : ∀ σ j, (M σ j).det ≠ 0) (k : I) :
    Erdos364.Relative.Neutral.HasWindows Y.cut L D' Y.top (Y.arg k).x
      (Y.tests D' M τ hτ Y.top) := by
  intro W a ha σ j
  have hh := (Y.seen D' M τ hτ ha.assigns Y.top).mp ha
  exact recover_matrix rfl (M σ j) (h σ j) (hh σ j) k

end Bundle
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Bundle.covered
#print axioms Erdos137.Taps.Bundle.win_value
