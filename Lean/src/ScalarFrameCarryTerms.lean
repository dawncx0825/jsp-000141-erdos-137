import ScalarFrameCarryGraded
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


structure Terms (I : Type) where
  degree : I → ℕ
  tail : I → Bool

namespace Terms
variable {I : Type} [Fintype I] (p : Terms I) (j : ℕ)

def kept := univ.filter fun i => p.degree i = j ∧ p.tail i = false
def known := univ.filter fun i => p.degree i < j ∨ p.degree i = j ∧ p.tail i = true
def total (T : R) (x : I → R) := ∑ i, T^(p.degree i)*x i
def remove (T : R) (x : I → R) := ∑ i ∈ p.known j, T^(p.degree i)*x i
def coeff (x : I → F) := ∑ i ∈ p.kept j, x i

theorem isolate (s : Slice R F j) (x : I → R) :
    s.proj (p.total s.T x) - s.proj (p.remove j s.T x) =
      s.inject (p.coeff j (s.residue ∘ x)) := by
  simp only [total,remove,coeff,known,kept,map_sum,Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (p.degree i) j with h|h|h
  · simp [h,h.ne]
  · cases p.tail i <;> simp [h,s.inject_apply]
  · simp [h.ne',not_lt_of_ge h.le,s.drop h]

theorem factors (s : Slice R F j) (x y : I → R)
    (hx : s.proj (p.total s.T x) = s.proj (p.total s.T y))
    (hk : ∀ i ∈ p.known j, x i = y i) :
    p.coeff j (s.residue ∘ x) = p.coeff j (s.residue ∘ y) := by
  have he : p.remove j s.T x = p.remove j s.T y :=
    sum_congr rfl fun i hi => by rw [hk i hi]
  apply s.inj
  rw [← p.isolate j,← p.isolate j,hx,he]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {θ : Plane}
  {x : W.Val (fun _ => I → R)}

theorem recover (s : Slice R F j)
    (hx : W.At θ (fun t w => s.proj (p.total s.T (x t w))))
    (hk : ∀ i ∈ p.known j, W.At θ (fun t w => x t w i)) :
    W.At θ (fun t w => p.coeff j (s.residue ∘ x t w)) := by
  have h : W.At θ (fun t w (i : ↥(p.known j)) => x t w i.val) :=
    World.at_pi.mpr fun i => hk i.val i.property
  refine (hx.pair h).of_factors (.of_forall fun t y z he => ?_)
  exact p.factors j s _ _ (congrArg Prod.fst he) fun i hi =>
    congrFun (congrArg Prod.snd he) ⟨i,hi⟩

end Terms

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
