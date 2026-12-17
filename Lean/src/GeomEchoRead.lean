import GeomEcho

/- Each additional term is paid directly from the original active
   sweep. In particular the terms do not require independent copies
   of any reading or intermediate signal. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Filter Finset Cascade Prelude
open Hermite MvPolynomial Newton
open scoped Classical

theorem Bracket.Fed.sum_on {K X D J I : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
    {P : Mux K A J D N} {v : FinPlace K} {κ T : ℝ} {L : ScaledModel v κ}
    {S : Mux.Schedule P v κ} {R : S.Run T L}
    [Fintype D] [Fintype J] [Finite X] [Nonempty X]
    {V : Read L.series R.env} {c : Sector} {G : ℝ → ℝ} {s : Finset I} {x : I → Lift L R.Data}
    (h : ∀ i ∈ s, Fed R V c G (x i)) : Fed R V c G (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Fed.zero
  | insert i d hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

namespace Clock.Echo
variable {K X D I : Type} [Field K] [NumberField K]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ} {c : I ↪ D}
    (Y : Echo K c n) (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
    {v : FinPlace K} {κ T M u H r₀ : ℝ} {L : ScaledModel v κ}
    {S : Mux.Schedule (P.grid g n) v κ} (R : S.Run T L)
    {w : Axes c n → ℝ} (W : Chart L (shiftWeight w M))
    [Finite X] [Nonempty X] {a : Sector} {V : Read L.series R.env}
    {γ : Selected c n → Fin (n+1+1) → ℝ}
    (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u H r₀)
    (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u H T)

def output (i : Selected c n) : Lift L R.Data :=
  fun t x => eval₂Hom R.σ (W.x t.1) (Y.final B P g R.e x i)

def variation (i : Selected c n) (q : ℕ) : Lift L R.Data :=
  (∑ t : Socket c n q × Bool, feed c P g t.1.val.1 t.1.val.2 R (B.twist t.2) t.2 W
      (Y.add q i t)) +
    ∑ k : Live c n q, Bracket.Fed.multiply W (Y.send q i k)
      (B.value P g R W k.val.1 (k.val.2.val+1))

omit [Finite X] [Nonempty X] in
theorem expansion (i : Selected c n) :
    Y.output B P g R W i = B.value P g R W i 0 +
        ∑ q ∈ range (beginAt c i), Y.variation B P g R W i q := by
  funext t x
  simp only [output,final,variation,changeAt,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_map_hom,
    R.emb,Pi.add_apply,Finset.sum_apply,feed,atom,atomValue,Device.localValue,Device.value,
    Bracket.Fed.multiply]

set_option maxHeartbeats 1100000 in
theorem covered [L.WindowLaws] [Profiles]
    (hc : ∀ k : Selected c n, ((P.grid g n).win k.val).cut = .full a)
    (hn : S.h = 1) (hv : Bracket.cap R ≤ V)
    (hm : M ≤ H/2*r₀) (hy : Y.Valid v w M)
    (hd : ∀ p (j : Fin (n+2)),
      Cascade.D (profile c P g b ht p).column (j.val+1) = w (p,j))
    (hx : ∀ p j, j < n+2 → Bracket.Fed R V a ((profile c P g b ht p).column.F (j+1))
      (B.value P g R W p (j+1)))
    (h₀ : ∀ p, Bracket.Fed R V a ((profile c P g b ht p).G 0) (B.value P g R W p 0))
    (i : Selected c n) :
    Bracket.Fed R V a ((profile c P g b ht i).G 0) (Y.output B P g R W i) := by
  rw [expansion]
  apply (h₀ i).add
  refine Bracket.Fed.sum_on fun q hq => ?_
  have he := mem_range.mp hq
  let z := profile c P g b ht i
  have hg := z.available 0 (by omega)
  refine Bracket.Fed.add (Bracket.Fed.sum fun t => ?_) (Bracket.Fed.sum fun k => ?_)
  · obtain ⟨ha,r,hr⟩ := hy.add q i he t
    have h := feed_fed c P g b ht r t.1.val.1 t.1.val.2 t.1.property R (B.twist t.2) t.2
      W (Y.add q i t) (hc _) hn hv hm ha (by rw [hd _ r.val.2]; exact hr)
    exact h.restrict ((profile c P g b ht r.val.1).available _ (Nat.lt_succ_of_lt r.val.2.isLt))
      hg (fun _ _ => early_le c P g b ht i r he)
  obtain ⟨ha,hp⟩ := hy.send q i he k
  have hu := hx k.val.1 _ k.val.2.isLt
  let j := k.val.2.val
  let l := (b k.val.1).fit (ht k.val.1)
  have hpos : 0 < w k.val - M := by
    change 0 < w (k.val.1,k.val.2) - M
    rw [← hd]
    exact lt_of_lt_of_le (mul_pos l.budget (l.positive.trans_le (l.lower _)))
      (l.net_score (Nat.succ_lt_succ k.val.2.isLt) hm)
  exact Bracket.Fed.scaled W (Y.send q i k) hu
    (l.strip.column.radial_F (j+1) (Nat.succ_lt_succ k.val.2.isLt)) hg hpos hp ha
    (fun _ hr => early_shift c P g b ht i k he hm (by rw [hd _ k.val.2]) hr)

end Clock.Echo
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Clock.Echo.covered
