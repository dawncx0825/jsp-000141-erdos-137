import ScalarFrameCarryLinked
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



theorem Linked.refl {G : Type} [AddCommGroup G] {x : W.Val (fun _ => G)}
    {S : Sector} (ht : W.Typed S x) (h₀ : W.At 0 x) : Linked W S t x x := by
  refine ⟨ht,ht,h₀,h₀,?_⟩
  rw [sub_self]
  exact W.at_const (up t) (X:=fun _ => G) (fun _ => 0)

namespace Terms
variable [Finite R] [Finite F] {d n : ℕ} {a : Angle} {p : Terms I} {q : Terms J}
    {g : Gradient} {x : W.Val (fun _ => I → R)} {y : W.Val (fun _ => J → R)}
    {z : W.Val (fun _ => I × J → R)}
    {T : R} {r : R →+* F}
    {x₀ y₀ z₀ : W.Val (fun _ => R)}
    {x₁ y₁ : W.Val (fun _ => Fin n → F)} {z₁ : W.Val (fun _ => Fin (2*n) → F)}

structure Traces (W : World L) (g : Gradient) (d : ℕ) (p : Terms I) (S : Sector)
    (x : W.Val (fun _ => I → R)) (T : R) (r : R →+* F) (t : ℝ)
    (x₀ : W.Val (fun _ => R)) (x₁ : W.Val (fun _ => Fin n → F)) : Prop where
  ready : Ready W g d p S x
  short : p.Short n
  raw : Linked W S t x₀ (fun i w => p.total T (x i w))
  field : Linked W S t (fun i w => p.fieldEval r n (x i w)) x₁

theorem Traces.gate
    (hx : Traces W g (d+1) p a.left x T r (3*t) x₀ x₁)
    (hy : Traces W g (d+1) q a.right y T r (3*t) y₀ y₁)
    (hz : Sample W a.mid z) (ht : 0 ≤ t) (ht' : t ≤ h) (hh : g.base ≤ h)
    (hθ : a.η/2*g.span ≤ g.slack) (hg : Gate W a x y z h)
    (hz₀ : W.Typed a.mid z₀) (hf₀ : W.At 0 z₀)
    (hz₁ : W.Typed a.mid z₁) (hf₁ : W.At 0 z₁)
    (hr : W.Has (mask a.all a.mid t R) (fun i w => x₀ i w * y₀ i w - z₀ i w))
    (hc : W.Has (mask a.all a.mid t (Fin (2*n) → F))
      (fun i w => convolve (x₁ i w) (y₁ i w) - z₁ i w)) :
    Traces W g d (p.join q) a.mid z T r t z₀ z₁ :=
  ⟨hx.ready.gate hy.ready hz hh hθ hg,short_join p q hx.short hy.short,
    Linked.gate a ht hx.raw hy.raw hz₀ (hz.typed.map (fun _ => (p.join q).total T))
      hf₀ (hz.floor.map (fun _ => (p.join q).total T)) (· * ·) sub_mul mul_sub hr
      (Gate.total_mask p q hg ht' T),
    Linked.gate a ht hx.field hy.field (hz.typed.map (fun _ => (p.join q).fieldEval r (2*n)))
      hz₁ (hz.floor.map (fun _ => (p.join q).fieldEval r (2*n))) hf₁
      convolve convolve_left convolve_right (Gate.field_mask p q hg ht' r hx.short hy.short) hc⟩

omit [Finite R] [Finite F] in
theorem Traces.readout {S : Sector} (j : Fin n) (s : Slice R F j.val)
    (hx : Traces W g 0 p S x s.T s.residue t x₀ x₁)
    (hp : h + g.depth*g.slack ≤ g.bonus) (ht : g.base+h-g.step*j.val ≤ t)
    (hm : W.At (up (g.base+h-g.step*j.val)) (fun i w => s.proj (x₀ i w))) :
    W.At (up (g.base+h-g.step*j.val)) (fun i w => x₁ i w j) :=
  (hx.field.map (Pi.evalAddMonoidHom _ j)).move ht
    (hx.ready.digit s hp ((hx.raw.map s.proj.toAddMonoidHom).move ht hm))

end Terms

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
