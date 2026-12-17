import ScalarFrameCarryGradient
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {I J : Type} [Fintype I] [Fintype J]
  {t b c h : ℝ}


namespace Terms
variable {p : Terms I} {q : Terms J} {g : Gradient} {d : ℕ}
  {x : W.Val (fun _ => I → R)} {y : W.Val (fun _ => J → R)}
  {z : W.Val (fun _ => I × J → R)} {a : Angle}

structure Ready (W : World L) (g : Gradient) (d : ℕ) (p : Terms I)
    (B : Sector) (x : W.Val (fun _ => I → R)) : Prop extends Sample W B x where
  depth : d ≤ g.depth
  cap : ∀ i, g.Capped d (p.degree i) (p.tail i)
  hot : ∀ i, W.At (up (g.temp d (p.degree i) (p.tail i))) (fun r w => x r w i)

omit [Fintype I] [Fintype J] in
theorem Ready.gate [Finite R]
    (hx : Ready W g (d+1) p a.left x) (hy : Ready W g (d+1) q a.right y)
    (hz : Sample W a.mid z) (hh : g.base ≤ h)
    (hθ : a.η/2 * g.span ≤ g.slack) (hg : Gate W a x y z h) :
    Ready W g d (p.join q) a.mid z := by
  have hd := Nat.le_of_succ_le hx.depth
  refine ⟨hz,hd,fun i => g.capped_add (hx.cap i.1) (hy.cap i.2),?_⟩
  rintro ⟨i,j⟩
  refine hg.at_pair hx.toSample hy.toSample hz i j ?_ (g.midtemp a hθ (hx.cap i) (hy.cap j))
    (hx.hot i) (hy.hot j)
  exact (g.temp_bounds (g.capped_add (hx.cap i) (hy.cap j))).2.trans
    ((sub_le_self _ (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) g.slack_pos)).trans hh)

theorem Ready.digit {C : Sector} {j : ℕ} (s : Slice R F j)
    (hx : Ready W g 0 p C x) (hp : h + g.depth*g.slack ≤ g.bonus)
    (hm : W.At (up (g.base+h-g.step*j)) (fun t w => s.proj (p.total s.T (x t w)))) :
    W.At (up (g.base+h-g.step*j)) (fun t w => p.coeff j (s.residue ∘ x t w)) := by
  refine p.recover j s hm (fun i hi => (hx.hot i).cool ?_)
  have hv := (Finset.mem_filter.mp hi).2
  simpa using g.lower h hp hv

end Terms

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
