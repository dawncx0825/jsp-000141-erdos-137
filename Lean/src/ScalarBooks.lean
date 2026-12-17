import ScalarSigned
import ScalarSource
import Mathlib.Tactic.Ring

/- The source/sink bookkeeping uses only signed elementary errors.
W(D_b) cancels exactly. In particular no pairing of two extensions
from different clusters, or even from the same cluster, is needed. -/
namespace Erdos137.Scalar
open Finset
noncomputable section
variable {A T S J I : Type} {atom : A → T → ℝ}

/-- A cost equal to a constant plus a finite real linear combination
of the atomic errors, with coefficients independent of the cutoff. -/
def Charge (atom : A → T → ℝ) (f : T → ℝ) (c : ℝ) : Prop :=
  (fun t => f t - c) ∈ signed atom

theorem Charge.add {f g : T → ℝ} {c d : ℝ} (h : Charge atom f c) (k : Charge atom g d) :
    Charge atom (fun t => f t + g t) (c+d) := by
  unfold Charge at *
  convert (signed atom).add_mem h k using 1
  ext t
  simp only [Pi.add_apply]
  ring

theorem charge_sum (s : Finset I) (f : I → T → ℝ) (c : I → ℝ)
    (h : ∀ i ∈ s, Charge atom (f i) (c i)) :
    Charge atom (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  unfold Charge at *
  convert (signed atom).sum_mem h using 1
  ext t
  simp only [Finset.sum_apply,Finset.sum_sub_distrib]

theorem Charge.repr {f : T → ℝ} {c : ℝ} (h : Charge atom f c) :
    ∃ (s : Finset A) (b : A → ℝ), ∀ t, f t = c + ∑ i ∈ s, b i * atom i t := by
  obtain ⟨s,b,hb⟩ := signed_repr atom h
  exact ⟨s,b,fun t => by rw [← hb]; ring⟩

namespace Sink
variable [Fintype S] [Fintype J]

/-- W b f t is the energy of D_b plus the core profile f at cutoff t.
C is the core quadratic form. The atom list may be shared by many
clusters. Core pairing is the polar form with its conventional factor 2. -/
structure Book (atom : A → T → ℝ) (J S : Type) [Fintype J] [Fintype S] where
  leaf : J → A
  pair : J → S → A
  C : (S → ℕ) → ℝ
  W : (J → ℕ) → (S → ℕ) → T → ℝ
  cz : C 0 = 0
  wz : ∀ t, W 0 0 t = 0
  cs : ∀ (Z : ℕ) (f : S → ℕ), C (fun s => Z*f s) = Z^2*C f
  polar : ∀ b f t, W b f t = W b 0 t + C f +
    ∑ j, ∑ s, (2*(b j:ℝ)*f s)*atom (pair j s) t

namespace Book
variable (P : Book atom J S)

/-- m further leaves, each with share 1/((Z+1)m), in addition to Z
equal indicator leaves of share 1/(Z+1). Empty packets use zero leaves. -/
def leafCost (Z m : ℕ) (b : J → ℕ) (t : T) :=
  ∑ j, (((Z:ℝ)+1)*m*b j)*atom (P.leaf j) t

def pairCost (b : J → ℕ) (f : S → ℕ) (t : T) :=
  ∑ j, ∑ s, (2*(b j:ℝ)*f s)*atom (P.pair j s) t

def dispersion (Z m : ℕ) (b : J → ℕ) (f : S → ℕ) (t : T) :=
  (Z:ℝ)*(Z+1)*P.C f + P.leafCost Z m b t - P.W b (fun s => Z*f s) t

theorem leaf_mem (Z m : ℕ) (b : J → ℕ) : P.leafCost Z m b ∈ signed atom := by
  have h := (signed atom).sum_mem (t := univ) (fun j _ =>
    (signed atom).smul_mem (((Z:ℝ)+1)*m*b j) (signed_atom atom (P.leaf j)))
  convert h using 1
  ext t
  simp [leafCost,Finset.sum_apply]

theorem pair_mem (b : J → ℕ) (f : S → ℕ) : P.pairCost b f ∈ signed atom := by
  have h := (signed atom).sum_mem (t := univ) (fun j _ =>
    (signed atom).sum_mem (t := univ) (fun s _ =>
      (signed atom).smul_mem (2*(b j:ℝ)*f s) (signed_atom atom (P.pair j s))))
  convert h using 1
  ext t
  simp [pairCost,Finset.sum_apply]

/-- Recovers the terminal extension from an auxiliary sink. -/
theorem source (Z m : ℕ) (b : J → ℕ) (f : S → ℕ) :
    Charge atom (fun t => P.dispersion Z m b f t + P.W b 0 t) (Z*P.C f) := by
  unfold Charge
  convert (signed atom).sub_mem (P.leaf_mem Z m b) (P.pair_mem b (fun s => Z*f s)) using 1
  ext t
  simp only [dispersion]
  rw [P.polar b (fun s => Z*f s),P.cs]
  simp only [Pi.sub_apply,pairCost]
  ring

/-- Each ordinary sink step is paid against the exact same extension
in its residual maximum. Its full self-energy disappears. -/
theorem sink (Z m : ℕ) (b : J → ℕ) (f : S → ℕ) :
    Charge atom (fun t => P.dispersion Z m b 0 t + P.W b f t) (P.C f) := by
  unfold Charge
  convert (signed atom).add_mem (P.leaf_mem Z m b) (P.pair_mem b f) using 1
  ext t
  simp only [dispersion]
  rw [P.cz,P.polar b f]
  simp only [Pi.add_apply,pairCost,Pi.zero_apply,mul_zero,show (fun _ : S => (0:ℕ)) = 0 from rfl]
  ring

end Book
end Sink
end
end Erdos137.Scalar
