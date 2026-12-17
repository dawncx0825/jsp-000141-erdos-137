import ScalarFrameGate
import ScalarFrameCutFresh

/- Finite-shadow form of S, Lemma C1-marker. The sectors of child
outputs are restored by the literal shadow after each bilinear gate.
Leaf-height conventions follow OpenAI math d8a83e95, JetBounds/Requests.lean
(Apache 2.0). -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

theorem leaf_request {p : Nat.Primes} {q t : ℝ} (b : Budget p)
    (hq : 0 < q) (a : Angle) (D : Band) (ht : 0 ≤ t) :
    (Strip.leaf b hq a D t).Wants q (a.leaf D) t := by
  constructor
  · intro r hr
    refine (Strip.leaf_le hq r hr).trans ?_
    by_cases h : q*r ∈ a.leaf D
    · rw [(a.leaf D).up_of_mem _ _ h,max_eq_right ht]
    rw [(a.leaf D).up_of_notMem _ _ h]
    exact ht
  intro r hr h
  refine le_antisymm ((Strip.leaf_le hq r hr).trans ?_) (Strip.nonneg _ _)
  rw [(a.leaf D).up_of_notMem _ _ h]

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {P : Prism v.resPrime K} {b : Budget v.resPrime}
  {T : Jets.Frame L.series P b} {τ : Gal(K/ℚ)}
  {m : ℕ} {a : Angle} {I : Sector} {D : Band} {t : ℝ}

/-- An ordinary marker at a leaf, followed by additions, integral
coefficients and shadowed sums of bilinear products. -/
inductive Emits (L : ScaledModel v κ) (W : World L.series) (τ : Gal(K/ℚ)) :
    Sector → Band → ℕ → ℝ → W.Val (fun _ => 𝓞 K) → Prop
  | idle {I D t x} (ht : W.Typed I x) (hf : W.At 0 x) : Emits L W τ I D 0 t x
  | tap {I D j t x} (hx : W.HasTapMod (.full I) t 0 x) : Emits L W τ I D j t x
  | leaf {I D t x} (hx : L.RealizesProfile W (.full I) (Band.up D 0 t) (τ⁻¹ • x)) :
      Emits L W τ I D 1 t x
  | add {I D j t x y} (hx : Emits L W τ I D j t x) (hy : Emits L W τ I D j t y) :
      Emits L W τ I D j t (x+y)
  | smul {I D j t x} (hx : Emits L W τ I D j t x) (z : 𝓞 K) :
      Emits L W τ I D j t (z • x)
  | gate {a : Angle} {D j l t} {n : ℕ} {x y : Fin n → W.Val (fun _ => 𝓞 K)}
      {z : W.Val (fun _ => 𝓞 K)}
      (hx : ∀ i, Emits L W τ a.left (a.leaf D) j (3*t) (x i))
      (hy : ∀ i, Emits L W τ a.right (a.leaf D) l (3*t) (y i))
      (hz : W.Typed a.mid z)
      (hc : W.HasTapMod (output a) t 0 (z - ∑ i, x i * y i)) :
      Emits L W τ a.mid D (j+l) t z

private theorem restore_mix {ι : Type} {u : Ultrafilter ι} {S : Series u}
    {p : Nat.Primes} {b : Budget p} {P : Prism p K} (R : Jets.Frame S P b)
    {Ω : World S} {s : Jets.Slot p K} {f g k : Strip b} {j l : ℕ}
    (hm : s.1 ≤ b.shifts) (hn : 2*(j+l) ≤ b.n)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    {n : ℕ} (x y : Fin n → Ω.Val R.X) (z : Ω.Val R.X)
    (hx : ∀ i, Ω.Has (R.jet a.left s j f).raw (x i))
    (hy : ∀ i, Ω.Has (R.jet a.right s l g).raw (y i))
    (hz : Ω.Typed a.mid z)
    (h : Ω.Supplies (output a) (R.jet a.mid s (j+l) k) (z - ∑ i, x i * y i)) :
    Ω.Has (R.jet a.mid s (j+l) k).raw z := by
  have hback := World.has_res (x:=z)
    (P:=(R.jet a.mid s (j+l) k).raw.focus a.all 0) a.mid_le
  rw [Probe.res_focus _ _ a.mid_le] at hback
  have he : Ω.Supplies (output a) (R.jet a.mid s (j+l) k) (∑ i, x i * y i) := by
    unfold World.Supplies
    exact World.has_sum (x:=fun i => x i * y i)
      fun i _ => gate_product R hm hn hf hg (hx i) (hy i)
  have heq := h.add he
  rw [sub_add_cancel] at heq
  exact hback.mpr ⟨hz,heq⟩

theorem gate_emit {f g k : Strip b} {j l : ℕ}
    (hm : m ≤ b.shifts) (hn : 2*(j+l) ≤ b.n)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k) (hk : k.Ceil t)
    {n : ℕ} {x y : Fin n → W.Val (fun _ => 𝓞 K)} {z : W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i, W.Has (T.jet a.left (m,emb v τ) j f).raw (T.push W (x i)))
    (hy : ∀ i, W.Has (T.jet a.right (m,emb v τ) l g).raw (T.push W (y i)))
    (hz : W.Typed a.mid z)
    (hc : W.HasTapMod (output a) t 0 (z - ∑ i, x i * y i)) :
    W.Has (T.jet a.mid (m,emb v τ) (j+l) k).raw (T.push W z) := by
  refine restore_mix T (s:=(m,emb v τ)) hm hn hf hg
    (fun i => T.push W (x i)) (fun i => T.push W (y i)) (T.push W z)
    hx hy (hz.map (fun i => T.global i)) ?_
  have hh : W.Supplies (output a) (T.jet a.mid (m,emb v τ) (j+l) k)
      (T.push W (z - ∑ i, x i * y i)) :=
    Jets.Frame.supply_exact (T:=T) (T.ceil_jet a.mid (m,emb v τ) (j+l) hk) hc
  simp only [map_sub,map_sum,map_mul] at hh
  exact hh

end
end Erdos137.Scalar.Frame.Cold
