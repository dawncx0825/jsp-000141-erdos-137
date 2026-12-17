import ScalarFrameCarryTraces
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


namespace Uniform
variable [IsDomain R] (s : Uniform R F) {n N d : ℕ} {g : Gradient}
    {C : Sector} {x : W.Val (fun _ => R)}

theorem trace_seed (hN : 0 < N) (hxn : W.Typed C x) (hx₀ : W.At 0 x)
    (hd : d ≤ g.depth) (hn : 0 < n) (hs : g.step*2^d*n = g.span)
    (hx : W.At (up (g.base-g.span + g.bonus*2^d)) x)
    (hi : ∀ i : Fin n, W.At (up (g.base-g.step*2^d*i.val)) (fun r w => s.parse (x r w) n i)) :
    Terms.Traces W g d (leaf n) C (fun r w => s.series N n (x r w))
      (s.cut N s.T) (s.base hN) t (fun r w => s.cut N (x r w))
      (fun r w => s.parse (x r w) n) := by
  refine ⟨s.seed hxn hx₀ hd hn hs hx hi,leaf_short n,?_,?_⟩
  · simp only [s.series_total]
    exact Linked.refl (hxn.map (fun _ => s.cut N)) (hx₀.map (fun _ => s.cut N))
  simp only [s.series_field]
  exact Linked.refl (hxn.map (fun _ y => s.parse y n)) (hx₀.map (fun _ y => s.parse y n))

theorem trace_read {I : Type} [Fintype I] {p : Terms I}
    {x : W.Val (fun _ => I → s.Trunc N)} {x₀ : W.Val (fun _ => s.Trunc N)}
    {x₁ : W.Val (fun _ => Fin N → F)} (hN : 0 < N)
    (hx : Terms.Traces W g 0 p C x (s.cut N s.T) (s.base hN) t x₀ x₁)
    (hp : h + g.depth*g.slack ≤ g.bonus) (ht : g.base+h ≤ t) (j : Fin N)
    (hm : W.At (up (g.base+h-g.step*j.val)) (fun i w => (s.slice j.isLt).proj (x₀ i w))) :
    W.At (up (g.base+h-g.step*j.val)) (fun i w => x₁ i w j) :=
  hx.readout j (s.slice j.isLt) hp
    ((sub_le_self _ (mul_nonneg (g.pos.trans g.pos') (Nat.cast_nonneg _))).trans ht) hm

end Uniform

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
