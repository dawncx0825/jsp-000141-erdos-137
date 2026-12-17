import ScalarFramePriorMate

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {K : Type} [Field K] [NumberField K] {t : ℝ}

variable {n : ℕ} {J : Sector} {α β : 𝓞 K}


omit [NumberField K] in
theorem product (a : Angle) (ht : 0 ≤ t) (B : Bil K n)
    {x y z w : Data W K n}
    (hx : Matched W a.left (3*t) α x y) (hz : Matched W a.right (3*t) β z w) (j : Fin n) :
    W.HasTapMod (output a) t 0 (fun i u =>
      B.prod (y i u) (w i u) j - (α*β)*B.prod (x i u) (z i u) j) := by
  simp only [Bil.prod,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact World.hasTapMod_pointwise_sum fun k _ =>
    mate_mul a ht (weighted hx (B.fst j k)) (weighted hz (B.snd j k))

theorem transfer {c : Cut} {x y z w : W.Val (fun _ => 𝓞 K)}
    (hx : W.Typed c.J x) (hy : W.Typed c.J y)
    (h₁ : W.At 0 x) (h₂ : W.At 0 y)
    (hz : W.HasTapMod c t 0 (fun i u => z i u - x i u))
    (hw : W.HasTapMod c t 0 (fun i u => w i u - y i u))
    (hh : W.HasTapMod c t 0 (fun i u => w i u - α*z i u)) :
    Mate W c.J t α x y := by
  refine ⟨hx,hy,h₁,h₂,?_⟩
  have hm : W.HasTapMod c t 0 (fun i u => y i u - α*x i u) := by
    refine ((hh.sub hw).add (hz.mul_left α)).congr (.of_forall fun i => funext fun u => ?_)
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  exact hm.at_exact (hy.sub (hx.map (fun _ r => α*r)))

theorem gate (a : Angle) (ht : 0 ≤ t) (B : Bil K n)
    {x y z w v v' : Data W K n}
    (hx : Matched W a.left (3*t) α x y) (hz : Matched W a.right (3*t) β z w)
    (hv : W.Typed a.mid v) (hv' : W.Typed a.mid v') (h₁ : W.At 0 v) (h₂ : W.At 0 v')
    (hc : ∀ j, W.HasTapMod (output a) t 0
      (fun i u => B.prod (x i u) (z i u) j - v i u j))
    (hc' : ∀ j, W.HasTapMod (output a) t 0
      (fun i u => B.prod (y i u) (w i u) j - v' i u j)) :
    Matched W a.mid t (α*β) v v' := by
  intro j
  exact transfer (hv.map (fun _ r => r j)) (hv'.map (fun _ r => r j))
    (h₁.map (fun _ r => r j)) (h₂.map (fun _ r => r j)) (hc j) (hc' j) (product a ht B hx hz j)

end
end Erdos137.Scalar.Frame.Cold.Prior
