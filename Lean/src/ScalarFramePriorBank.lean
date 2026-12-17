import ScalarFramePriorArchive
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.WindowPrice.Price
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

structure Bank (K : Type) [Field K] {Y : Type} (N : Env Y) where
  I : Type
  [indices : Fintype I]
  sector : I → Sector
  f : Y → I → 𝓞 K
  typed : ∀ j, N.Typed (sector j) (fun y => f y j)
  sep : Function.Injective f

attribute [instance] Bank.indices
namespace Bank
variable (b : Bank K N)
def take (t : ℝ) : Test K N :=
  ∑ i, Test.tap ⟨.full (b.sector i),_,b.typed i,0⟩ t

omit [NumberField K] [Finite Y] [Nonempty Y] in
theorem taps : (b.take t).Taps := by simp [take,Test.Taps]

set_option maxHeartbeats 480000 in
theorem read (L : ScaledModel v κ) (t : ℝ) :
    (b.take t).read L = Read.tap (up t) (fun _ => id) := by
  refine Read.ext fun W y hy => ?_
  simp only [take,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    World.sees_tap,hy,true_and,mem_univ,forall_true_left]
  constructor
  · intro hs
    have h : W.At (up t) (fun i w => b.f (y i w)) :=
      World.at_pi.mpr fun j => (hs j).at_exact (hs j).typed
    exact h.of_factors (.of_forall fun i s t h => b.sep h)
  intro hs j
  exact World.hasTapMod_of_at (x:=fun i w => b.f (y i w) j) (hy.typed (.of_forall fun _ => b.typed j))
    (hy.zero.map (fun _ z => b.f z j)) (hs.map (fun _ z => b.f z j)) (by simp)

variable {U : I → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {sector : I → Sector}
theorem price [Profiles] (B : WindowPrice.System K)
    (b : Bank K (Env.pi fun i => Env.atom (sector i) (U i))) (ht : 0 ≤ t) :
    B.C.cost (b.take t) = ∑ i, (sector i).mass*t*log (Nat.card (U i)) := by
  refine B.C_transfer.eq (.cost _) (.const _) fun L => ?_
  rw [← Asymptotic.const_inj (u:=L.U),L.const_testPrice,b.read,map_sum]
  simp only [Read.cost_tap_id_pi,Read.cost_tap_id_atom_up ht]
end Bank

end
end Erdos137.Scalar.Frame.Cold.Prior
