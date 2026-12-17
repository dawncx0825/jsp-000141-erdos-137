import GeomLiveAverage
import GeomLetterPrice

/- Evaluation at the actual independent seed slots of a single
   occupied sheet. The common mean of each letter is algebraic. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) {b : ℕ} (s : part G D n q)

def seedAt : Fin (G.group m.1).J.N ↪ ((G.mux P).grid g n).Noise where
  toFun i := tapAt (pin G D m) (G.mux P) g (exitAt G (D := D) m n q (s,i))
    (s.val (pin G D m i))
  inj' _ _ h := (pin G D m).injective (congrArg (fun z => z.1.1) h)

def origin (b : ℕ) (p : Edge G (D := D) m n q) : E :=
  if p.val.2.val = 0 then 0 else (G.group m.1).center b m.2 p.val.1.property.choose

def obs (x : ((G.mux P).grid g n).Assign b) : Vec (Edge G (D := D) m n q) :=
  Device.raw (G.mux P) g (algebraMap E (AlgebraicClosure E)) τ x -
    fun i => v.embedding (origin G m b i)

theorem origin_at (b : ℕ) (i : Fin (G.group m.1).J.N) :
    origin G m b (exitAt G (D := D) m n q (s,i)) = (G.group m.1).center b m.2 i := by
  have hz : (exitAt G (D := D) m n q (s,i)).val.2.val ≠ 0 :=
    Nat.succ_ne_zero (s.val (pin G D m i)).val
  rw [origin,ite_eq_right hz]
  exact congrArg _ ((pin G D m).injective (exitAt G (D := D) m n q (s,i)).val.1.property.choose_spec)

theorem obs_at (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
    (x : ((G.mux P).grid g n).Assign b) :
    Layer.view (exitAt G (D := D) m n q) (obs G P g m v τ x) s =
      Joint.Noise.vector ((G.group m.1).J.centered v.embedding ((G.group m.1).signal m.2)
        (x.1 s.val)) (fun _ (u : Seed b) => τ (Seed.value (AlgebraicClosure E) u))
        (x.2 ∘ seedAt G P g m s) := by
  funext i
  let p := exitAt G (D := D) m n q (s,i)
  let j := s.val (pin G D m i)
  let a : Socket (pin G D m) n (q+1) := ⟨(p,j),rfl⟩
  change τ (Device.base _ _ _ _ p) - v.embedding (origin G m b p) = _
  have hh := Device.base_at (G.mux P) g (algebraMap E (AlgebraicClosure E)) v.embedding τ x he a
  change τ (Device.base _ _ _ _ p) = _ at hh
  rw [hh,origin_at G m s b i,Joint.Noise.vector,Joint.Batch.center_image]
  have hp : ((G.mux P).grid g n).page p.val.1.val j = s.val :=
    Clock.page_path (pin G D m i) s.val
  unfold Device.input
  change v.embedding ((((G.mux P).grid g n).win p.val.1.val).x
    (x.1 (((G.mux P).grid g n).page p.val.1.val j))) + _ - _ = _
  rw [hp]
  rfl

theorem place_obs (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
    (x : ((G.mux P).grid g n).Assign b) :
    place G P g m hk v (obs G P g m v τ x) s =
      (↑(√((G.group m.1).gain κ ((G.mux P).factor g s.val))):ℂ) •
        (G.group m.1).noisy hk m.2 v.embedding (fun _ (u : Seed b) =>
          τ (Seed.value (AlgebraicClosure E) u)) (x.1 s.val) (x.2 ∘ seedAt G P g m s) := by
  rw [place,obs_at G P g m v τ s he x,Joint.Batch.noisy]
  simp only [amplitude,Complex.ofReal_mul,Complex.ofReal_inv,mul_inv_rev,inv_inv,smul_smul,div_eq_mul_inv]

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.obs_at
#print axioms Erdos137.Relative.Multiplex.Gather.place_obs
