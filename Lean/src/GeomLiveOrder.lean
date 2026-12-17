import GeomLayerTri
import GeomFilteredPort

/- At a live edge the output matrix comes from the preceding
   sheet, and the input matrix from the current sheet. They
   compare at the same frequency. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Cascade.Async Hermite Joint
open scoped Classical BigOperators
variable {D E X : Type} [Field E] [NumberField E] [Fintype D] [DecidableEq D]
    {A : Env X} {n : ℕ} (P : Mux E A Unit D 1) (g : Factor)
    (J : Pieces E) (c : Fin J.N ↪ D) (σ : E →+* ℂ)
    {κ d : ℝ} (hk : 0 < κ) (hd : 0 < d) (z : WindowProtocol D n → ℝ)

def input (q : ℕ) : Mat (Live c n q) :=
  Layer.block (first c n q) (fun s i j =>
    ((J.split σ hk hd).L i j : ℂ) / (z s.val : ℂ)) 1

def output : (q : ℕ) → Mat (Live c n q)
  | 0 => fun i j => if i = j then 1 else 0
  | q+1 => Layer.block (second c n q) (fun s i j =>
      (z s.val : ℂ) * ((J.split σ hk hd).U i j : ℂ)) 1

theorem order (hJ : ∀ i, P.base (c i) = J.band i) (hz : ∀ s, 0 < z s) (q : ℕ) :
    Layer.Order (ν c P g) (output J c σ hk hd z q) (input J c σ hk hd z q) where
  up k r hm he := by
    cases q with
    | zero => exact False.elim (hm (ite_eq_right he))
    | succ q =>
      rw [output] at hm
      obtain ⟨s,i,j,rfl,rfl,h,hn⟩ := Layer.off_block _ hm he
      have hs := J.band_order hk (J.upper_support σ hk hd hn (fun e => h (by simp [e])))
      rw [second_freq,second_freq,hJ,hJ]
      exact mul_lt_mul_of_pos_left (hs.trans_lt (J.band j).lt)
        (inv_pos.mpr (P.factor g s.val).property)
  down r i hm he := by
    unfold input at hm
    obtain ⟨s,j,k,rfl,rfl,h,hn⟩ := Layer.off_block _ hm he.symm
    have hs := J.band_order hk (J.lower_support σ hk hd hn.symm (fun e => h (by simp [e])))
    rw [first_freq,first_freq,hJ,hJ]
    exact mul_lt_mul_of_pos_left ((J.band k).lt.trans_le hs)
      (inv_pos.mpr (P.factor g s.val).property)
  diagU k := by
    cases q with
    | zero => simp [output]
    | succ q =>
      rw [output]
      apply Layer.nonzero
      intro s i
      rw [J.U_eq σ hk hd i]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hz s.val).ne')
        (Complex.ofReal_ne_zero.mpr (J.diagonals σ hk hd i).2.ne')
  diagL k := by
    apply Layer.nonzero
    intro s i
    rw [J.L_eq σ hk hd i]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (J.diagonals σ hk hd i).1.ne')
      (Complex.ofReal_ne_zero.mpr (hz s.val).ne')

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.order
