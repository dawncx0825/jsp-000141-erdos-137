import ScalarFrameCarryFleet
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


open Jets
variable {K P : Type} [Field K] [NumberField K] {n d N : ℕ}
    {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {T U : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    [Finite F] [IsDomain R]
    {M : P → MatrixAt K n} {A : Model K n δ R F} {g : Gradient}
    {x : P → Data W K n} {a : Angle} {m : ℕ}

namespace Model
structure Chart (M : P → MatrixAt K n) (A : Model K n δ R F)
    (x : P → Data W K n) (h : ℝ) (g : Gradient) (N : ℕ) (hN : 0 < N)
    (C : Circuit K P n e weight I d T J) (m : ℕ) where
  D : Type
  [finite : Fintype D]
  p : Terms D
  tuple : W.Val (fun _ => D → A.s.Trunc N)
  pure : W.Val (fun _ => Fin m → F)
  recover : ∀ z, A.Descent M W N x h C z →
    Terms.Traces W g d p J tuple (A.s.cut N A.s.T) (A.s.base hN) (levelTop h d) z pure

attribute [instance] Chart.finite

namespace Chart
variable {hN : 0 < N}

def start (l : P) (hw : weight l = 1/(2:ℝ)^d) (hi : ∀ i, I l i = J)
    (m : ℕ) (Z : Fin n → Vec K n) (hn : 0 < m)
    (ht : W.Typed J (x l)) (h₀ : W.At 0 (x l))
    (hd : d ≤ g.depth) (hs : g.step*2^d*m = g.span)
    (hraw : W.At (up (g.base-g.span + g.bonus*2^d)) (x l))
    (hi' : ∀ i : Fin m, W.At (up (g.base-g.step*2^d*i.val))
      (fun r w => A.s.parse (Polynomial.evaluate A.r A.s.T n (M l (x l r w))) m i)) :
    Chart M A x h g N hN (.leaf (e:=e) l hw hi Z) m where
  D := Option (Fin m)
  p := leaf m
  tuple := fun r w => A.s.series N m (Polynomial.evaluate A.r A.s.T n (M l (x l r w)))
  pure := fun r w => A.s.parse (Polynomial.evaluate A.r A.s.T n (M l (x l r w))) m
  recover z hz := by
    change z = (fun r w => A.extraction N (M l (x l r w))) at hz
    subst z
    let f := fun y => Polynomial.evaluate A.r A.s.T n (M l y)
    exact A.s.trace_seed hN (ht.map (fun _ => f)) (h₀.map (fun _ => f)) hd hn hs
      (hraw.map (fun _ => f)) hi'

variable {C : Circuit K P n e weight I (d+1) T a.left}
    {D : Circuit K P n e weight I (d+1) U a.right}

def join (left : Chart M A x h g N hN C m) (right : Chart M A x h g N hN D m)
    (he : a.η ≤ e) (hd : Disjoint T U) (B : Bil K n)
    (tuple : W.Val (fun _ => left.D × right.D → A.s.Trunc N))
    (pure : W.Val (fun _ => Fin (2*m) → F))
    (ht : 0 ≤ h) (hb : g.base ≤ levelTop h d)
    (hθ : a.η/2*g.span ≤ g.slack)
    (haux : Sample W a.mid tuple) (hfield : Sample W a.mid pure)
    (hg : let _ := A.s.finite_trunc N
          Terms.Gate W a left.tuple right.tuple tuple (levelTop h d))
    (hp : W.Has (mask a.all a.mid (levelTop h d) (Fin (2*m) → F))
       (fun r w => convolve (left.pure r w) (right.pure r w) - pure r w)) :
    Chart M A x h g N hN (.gate a he hd C D B) (2*m) where
  D := left.D × right.D
  p := left.p.join right.p
  tuple := tuple
  pure := pure
  recover z hz := by
    let _ := A.s.finite_trunc N
    obtain ⟨r,s,hr,hs,ht',h₀,hm⟩ := hz
    have hx := left.recover _ hr
    have hy := right.recover _ hs
    rw [level_step] at hx hy
    exact hx.gate hy haux (Runtime.level_nonneg ht d) le_rfl hb hθ hg ht' h₀
      hfield.typed hfield.floor hm hp

end Chart
end Model

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
