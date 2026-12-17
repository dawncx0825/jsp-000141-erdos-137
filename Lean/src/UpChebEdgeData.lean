import UpChebEdgeProgram
import UpPolarSelectPaired
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {p : Fin G} {t : Fin (n+n)}
local notation "wd" => (fun _ : Fin G => n+n)
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

namespace Split
set_option quotPrecheck false
variable [Profiles] (W : WindowPrice.System K) (x : State K σ G (n+n))
    (D H : ℝ) (F : Split K Λ A B b p t) (L Q : Factor K n)
local notation "run" => F.program x D L Q (evenDepth n H)
local notation "firstRun" => F.program x D L 0 (evenDepth n H)

def leftPay (l : Λ) :=
  W.C.cost ((F.program x D 0 0 0).leftBase (F.S l)) / F.scale

def rightPay (z : ℝ) (l : Λ) :=
  W.C.cost ((F.program x D 0 0 0).yTest (F.T l) z) / F.scale

def leftMid (l : Λ) :=
  W.C.cost ((F.program x D 0 0 (evenDepth n H)).center (F.S l)) / F.scale

def take (h : Fin n → ℝ) (l : Λ) :=
  W.C.cost ((firstRun).xTest (F.S l) h) / F.scale

def gain (h : Fin n → ℝ) (l : Λ) :=
  F.take W x D H L h l - F.leftPay W x D l

def frontPay (l : Λ) :=
  W.C.cost ((run).forward (F.S l) (F.T l)) / F.scale

def rearPay (l : Λ) :=
  W.C.cost ((run).reverse (F.S l) (F.T l)) / F.scale

theorem frontPay_eq (l : Λ) :
    F.frontPay W x D H L Q l =
      F.take W x D H L (innerPoint n H) l + F.rightPay W x D H l := by
  have h₀ : (run).r 0 = H := by change evenDepth n H 0 = _; simp [evenDepth]
  unfold frontPay RowProgram.forward
  rw [paired_cost,add_div,h₀]
  rfl

structure Shared (f g : Split K Λ A B b p t) : Prop where
  cuts : f.c = g.c
  maps : f.g = g.g
  tests : f.T = g.T
  mass : f.ω = g.ω

theorem right_eq {F F' : Split K Λ A B b p t} (hs : F.Shared F') :
    F.rightPay W x D = F'.rightPay W x D := by
  cases F; cases F'; rcases hs with ⟨hc,hg,ht,hω⟩
  dsimp only at hc hg ht hω
  subst_vars
  rfl

variable [Fintype σ] [Nonempty σ] (U : σ → Split K Λ A B b p t)
  (s₀ : σ) (M R : σ → Factor K n)
  (g J : σ → Λ → Fin n → ℝ) (q : σ → Fin n → ℝ) (B₀ : Λ → ℝ)
  (Ext : (Λ → ℝ) → Prop) (u err τ ξ : ℝ)
local notation "Y₀" => (U s₀).rightPay W x D

/-- Inputs to the cost sweep are actual forward, reverse and center tests.
The common blank sector is charged exactly once. -/
theorem paired
    (hc : ∀ s, (U s).Shared (U s₀))
    (he : err ≤ ξ) (ht : τ ≤ ξ/2)
    (hs : ∀ l, (Y₀) (H/2+u) l - (u*B₀ l -
      (𝔼 s, extraBill H (innerPoint n H) (J s l) (q s))/2 + err) ≤
      (𝔼 s, (U s).frontPay W x D H (M s) (R s) l)/2 +
      (𝔼 s, (U s).rearPay W x D H (M s) (R s) l)/2 -
      (𝔼 s, (U s).leftMid W x D H l))
    (ha : ∀ s l, |(U s).leftMid W x D H l - (U s).leftPay W x D l -
      (H/2)*(∑ i, (g s l i-J s l i))| ≤ ξ/2)
    (hb : ∀ l, |(Y₀) (H/2+u) l - (Y₀) 0 l - (H/2+u)*B₀ l| ≤ ξ/2)
    (hy : ∀ l, |(Y₀) H l - (Y₀) 0 l - H*B₀ l| ≤ ξ)
    (hr : ∀ s, Ext (fun l =>
      (U s).rearPay W x D H (M s) (R s) l -
        ((U s).leftPay W x D l + (U s).rightPay W x D 0 l) -
        rearBill H (innerPoint n H) (g s l) (q s) - τ)) :
    Nonempty (PairData g J (fun s => (U s).gain W x D H (M s) (innerPoint n H)) Ext H ξ) := by
  refine ⟨{
    Q := q
    X := fun s => (U s).leftPay W x D
    x := fun s => (U s).take W x D H (M s) (innerPoint n H)
    d := fun s => (U s).leftMid W x D H
    R := fun s => (U s).rearPay W x D H (M s) (R s)
    Δ := fun s l => (U s).rearPay W x D H (M s) (R s) l -
        ((U s).leftPay W x D l + (U s).rightPay W x D 0 l) -
        rearBill H (innerPoint n H) (g s l) (q s) - τ
    Y := (Y₀) 0
    Y' := (Y₀) H
    v := (Y₀) (H/2+u)
    B := B₀
    u := u
    overhead := err
    τ := τ
    increment := fun _ _ => rfl
    small := he
    sweep := ?_
    active := ha
    blank := hb
    raised := hy
    rounded := ht
    loss := ?_
    extension := hr
    }⟩
  · intro l
    apply (hs l).trans
    refine le_of_eq (congrArg (fun z => z/2 + _ - _) ?_)
    refine expect_congr rfl (fun s _ => ?_)
    rw [frontPay_eq,right_eq W x D (hc s)]
  · intro s l
    rw [right_eq W x D (hc s),sub_add_cancel]

end Split
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Split.paired
