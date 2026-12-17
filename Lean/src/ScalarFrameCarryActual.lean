import ScalarFrameCarryInput
import ScalarFrameCarryKit
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Pool.Kit
open Erdos137.Up
variable {J : Type} [Fintype J] {Z : ℕ} {T : Finset (FinPlace K)} {v : FinPlace K}
  {d a b : ℕ} {C ε : ℝ} (r : Kit T v J Z n d C ε) (l : Leaves J Z)

abbrev site (i : Places T) := Local.model (r.ctx.divides i) (r.ctx.simple i) r.hn
def value (a b : ℕ) (i : Places T) (x : Symbols (d:=d) l v T n a b) :=
  Polynomial.evaluate (r.site i).r (r.site i).s.T n (r.matrix l (r.signal l a b x))
variable [IsGalois ℚ K] {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {k N : ℕ} {B : Sector} {t : ℝ}

theorem seed_actual (g : Places T → Gradient)
    (x : W.Val (fun _ => Symbols (d:=d) l v T n a b))
    (ht : W.Typed B x) (h₀ : W.At 0 x) (hN : 0 < N)
    (hd : ∀ i, k ≤ (g i).depth)
    (hn : ∀ i, 0 < extent l T n d a b i)
    (hs : ∀ i, (g i).step*2^k*(extent l T n d a b i) = (g i).span)
    (base : ∀ i j, (g i).base = (g j).base)
    (span : ∀ i j, (g i).span = (g j).span)
    (bonus : ∀ i j, (g i).bonus ≤ (g j).step)
    (hi : ∀ i, ∀ j : Fin (extent l T n d a b i),
      W.At (up ((g i).base-(g i).step*2^k*j.val))
        (fun z w => r.digits l a b (x z w) i j)) (i : Places T) :
    let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    let s := (r.site i).s
    Terms.Traces W (g i) k (leaf (extent l T n d a b i)) B
      (fun z w => s.series N (extent l T n d a b i) (r.value l a b i (x z w)))
      (s.cut N s.T) (s.base hN) t
      (fun z w => (r.site i).extraction N (r.matrix l (r.signal l a b (x z w))))
      (fun z w => r.digits l a b (x z w) i) := by
  let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
  have hx := Uniform.leaf_recovery (x:=x) k g
    (fun j y => r.digits l a b y j)
    (fun _ _ _ h => (r.digits l a b).injective (funext h)) hs base span bonus hi i
  exact (r.site i).s.trace_seed hN (ht.map (fun _ => r.value l a b i))
    (h₀.map (fun _ => r.value l a b i)) (hd i) (hn i) (hs i)
    (hx.map (fun _ => r.value l a b i)) (hi i)

omit [IsGalois ℚ K] in
theorem binary_length (hk : portion l = 1/(2:ℝ)^k) (i : Places T) :
    2^k * extent l T n d a b i = depths T n (denom J Z*d) (denom J Z*a) (denom J Z*b) i := by
  have hx := weight_count l
  rw [hk,one_div,← div_eq_inv_mul,div_eq_iff (by positivity),mul_comm] at hx
  have hm : denom J Z = 2^k * count l := by exact_mod_cast hx
  rw [extent,depth_mul,depth_mul (denom J Z),hm,mul_assoc]

omit [IsGalois ℚ K] in
theorem unit_length (hk : portion l = 1/(2:ℝ)^k)
    {g : Gradient} (i : Places T)
    (hw : g.step * depths T n (denom J Z*d) (denom J Z*a) (denom J Z*b) i = g.span) :
    g.step*2^k*extent l T n d a b i = g.span := by
  rw [← hw,← binary_length l hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

theorem upward_actual (g : Gradient) (i : Places T)
    (x : W.Val (fun _ => Symbols (d:=d) l v T n a b))
    (ht : W.Typed B x) (h₀ : W.At 0 x) (hd : k ≤ g.depth)
    (hs : g.step*2^k*(extent l T n d a b i) = g.span)
    (hi : ∀ j : Fin (extent l T n d a b i),
      W.At (up (g.base-g.span+g.step*2^k*j.val))
        (fun z w => r.digits l a b (x z w) i j)) :
    let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    let s := (r.site i).s
    Terms.Rising W g k (extent l T n d a b i) (leaf (extent l T n d a b i)) B
      (fun z w => s.series N (extent l T n d a b i) (r.value l a b i (x z w))) := by
  let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
  exact (r.site i).s.rising_seed (ht.map (fun _ => r.value l a b i))
    (h₀.map (fun _ => r.value l a b i)) hd hs hi

end Pool.Kit

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
