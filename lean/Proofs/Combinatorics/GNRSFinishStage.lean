import Proofs.Combinatorics.GNRSFinishQuiet
import Proofs.Combinatorics.GNRSFinishWeight

/-!
# The state of the induction

A stage is a system of active cells, one graph on the full vertex set,
and a bound on the total weight of the cells. The graph may change from
one stage to the next. Each cell has a triple of bounds (g, u, k) for
its own patterns. The largest triple is valid in every active cell, so
the starting weight depends on the excluded biclique alone.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u

/-- The constants of the induction. κ is the thickness of the recorded
handles and crosscaps, s the number of spare rows, L k the separation of
a leap with k jumps, and g, u, k are the largest bounds of a cell. -/
structure Bounds where
  κ : ℕ
  s : ℕ
  L : ℕ → ℕ
  g : ℕ
  u : ℕ
  k : ℕ

/-- The clique exclusions of order p = t+t prove the largest bounds. -/
structure Bounds.Valid (c : Bounds) (t : ℕ) : Prop where
  thick : 2*(t+t) ≤ c.κ
  rows : 2*(t+t+1)+2 ≤ c.s
  space : 8 ≤ c.L c.k
  genus : 2*((t+t)*(t+t))+1 ≤ c.g
  cross : PairGrid.needed (t+t) ≤ c.u
  jumps : Chord.jumpBound (t+t) ≤ c.k

/-- The weight of a new cell with no history. -/
def Bounds.top (c : Bounds) : ℕ := weight c.u c.k c.g c.u c.k

section Cells
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {T Z : Set V} {M : List V}
  {N D N' D' τ τ' t n d : ℕ} {c : Bounds}

/-- The three bounds of a cell, at all rows with s spare rows outside. -/
structure Active.Held (a : Active E T Z M n d) (c : Bounds) (g u k : ℕ) : Prop where
  thick : a.Free c.s (Thick c.κ g)
  nested : a.Free c.s (Nested · u)
  leap : a.Free c.s (Leaping (c.L k) k)

/-- An active cell with a channel of size at least N, D, and a valid
triple of weight at most τ. -/
def Loaded (c : Bounds) (E : SimpleGraph V) (T Z : Set V) (M : List V) (N D τ : ℕ) : Prop :=
  ∃ n d : ℕ, N ≤ n ∧ D ≤ d ∧ ∃ (a : Active E T Z M n d) (g u k : ℕ),
    g ≤ c.g ∧ u ≤ c.u ∧ k ≤ c.k ∧ a.Held c g u k ∧ weight c.u c.k g u k ≤ τ

theorem Loaded.mono (h : Loaded c E T Z M N D τ) (hN : N' ≤ N) (hD : D' ≤ D) (le : τ ≤ τ') :
    Loaded c E T Z M N' D' τ' := by
  obtain ⟨n,d,hn,hd,a,g,u,k,x,y,z,b,w⟩ := h
  exact ⟨n,d,hN.trans hn,hD.trans hd,a,g,u,k,x,y,z,b,w.trans le⟩

/-- The largest triple is always valid. -/
theorem Active.held (a : Active E T Z M n d) (v : c.Valid t) (ok : Narrow G E T Z)
    (no : NoBiclique G Z t) : a.Held c c.g c.u c.k :=
  ⟨free_thick ok no v.rows v.genus v.thick,free_nested ok no v.rows v.cross,
    free_leap ok no v.rows v.jumps v.space⟩

theorem Active.loaded (a : Active E T Z M n d) (v : c.Valid t) (ok : Narrow G E T Z)
    (no : NoBiclique G Z t) : Loaded c E T Z M n d c.top :=
  ⟨n,d,le_rfl,le_rfl,a,_,_,_,le_rfl,le_rfl,le_rfl,a.held v ok no,le_rfl⟩

omit [Fintype V] in
theorem Calm.raise [Fintype V] {j k : ℕ} (hj : 4 ≤ j) (jk : j ≤ k) (h : Calm E T Z M j) :
    Calm E T Z M k := by
  rcases h with h | ⟨n,d,a,hd,h⟩
  · exact .inl fun w => h (w.lower hj jk)
  exact .inr ⟨n,d,a,hd,fun w => h (w.lower hj jk)⟩

end Cells

/-- A system of loaded cells on one surface with Euler genus γ and q
holes, of total weight at most σ. -/
structure Stage (c : Bounds) (t : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (S Z : Set V) (q γ N D σ : ℕ) where
  f : Fin q → List V
  cell : Fin q → Set V
  net : Fin q → SimpleGraph V
  m : ℕ
  euler : m = γ+q
  surf : Surface S (Set.range f) m
  sys : Surface.System G Z surf cell net
  faith : Faithful G Z cell net
  no : NoBiclique G Z t
  supp : Supported G (unionCells S cell ∪ Z)
  clean : Disjoint S Z
  load : Fin q → ℕ
  total : ∑ i, load i ≤ σ
  cells : ∀ i, Loaded c (net i) (cell i) Z (f i) N D (load i)

/-- The effect of one surgery. For prescribed channel sizes N and D
afterwards there are sizes and an order K for which a system either has
only calm cells or can be replaced by one of smaller weight. A central
piece of the new graph gives one of the old graph. -/
def Advances (c : Bounds) (t : ℕ) : Prop :=
  ∀ σ N D : ℕ, ∃ N₁ D₁ K w : ℕ, 4 ≤ K ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V} {q γ : ℕ}
      (x : Stage c t G S Z q γ N₁ D₁ σ),
      (∀ i, Calm (x.net i) (x.cell i) Z (x.f i) K) ∨
      ∃ (H : SimpleGraph V) (S' Z' : Set V) (q' γ' : ℕ),
        0 < σ ∧ Nonempty (Stage c t H S' Z' q' γ' N D (σ-1)) ∧
        Z'.ncard ≤ Z.ncard + w ∧ γ' ≤ γ+2 ∧ q' ≤ q+1 ∧
        ∀ a g p k, Z'.ncard ≤ a → Central H S' a g p k → Central G S a g p k

/-- At most σ surgeries lead to calm cells. All constants are fixed
before the graph. -/
theorem Advances.finish {c : Bounds} {t : ℕ} (h : Advances.{u} c t) (σ : ℕ) :
    ∃ N D K α : ℕ, 4 ≤ K ∧
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V} {q γ : ℕ}
        (_ : Stage c t G S Z q γ N D σ) (a g p k : ℕ), K ≤ k → Z.ncard + α ≤ a →
        γ + 2*σ ≤ g → q + σ ≤ p → Central G S a g p (8*k+10) := by
  -- Finishing at once, when every cell is already calm.
  have stop {N D K : ℕ} (hK : 4 ≤ K) {σ : ℕ} {V : Type u} [Fintype V] {G : SimpleGraph V}
      {S Z : Set V} {q γ : ℕ} (x : Stage c t G S Z q γ N D σ)
      (calm : ∀ i, Calm (x.net i) (x.cell i) Z (x.f i) K) {a g p k : ℕ} (hk : K ≤ k)
      (ha : Z.ncard ≤ a) (hg : γ ≤ g) (hp : q ≤ p) : Central G S a g p (8*k+10) := by
    obtain ⟨f,cell,net,m,rfl,A,sys,ok,no,sup,_,_,_,_⟩ := x
    exact central_of_calm A sys ok no sup (hK.trans hk) (fun i => (calm i).raise hK hk)
      ha (hp.trans (le_max_right _ _)) hg
  induction σ with
  | zero =>
    obtain ⟨N,D,K,w,hK,step⟩ := h 0 0 0
    refine ⟨N,D,K,0,hK,?_⟩
    intro V _ G S Z q γ x a g p k hk ha hg hp
    rcases step x with calm | ⟨_,_,_,_,_,bad,_⟩
    · exact stop hK x calm hk (by omega) (by omega) (by omega)
    exact absurd bad (lt_irrefl 0)
  | succ σ ih =>
    obtain ⟨N₀,D₀,K₀,α,_,rest⟩ := ih
    obtain ⟨N,D,K,w,hK,step⟩ := h (σ+1) N₀ D₀
    refine ⟨N,D,max K K₀,w+α,hK.trans (le_max_left _ _),?_⟩
    intro V _ G S Z q γ x a g p k hk ha hg hp
    rcases step x with calm | ⟨H,S',Z',q',γ',_,⟨y⟩,hz,hγ,hq,back⟩
    · exact stop hK x calm ((le_max_left _ _).trans hk) (by omega) (by omega) (by omega)
    exact back _ _ _ _ (by omega) (rest y a g p k ((le_max_right _ _).trans hk)
      (by omega) (by omega) (by omega))

#print axioms Bounds.Valid
#print axioms Bounds.top
#print axioms Active.Held
#print axioms Loaded
#print axioms Loaded.mono
#print axioms Active.held
#print axioms Active.loaded
#print axioms Calm.raise
#print axioms Stage
#print axioms Advances
#print axioms Advances.finish

end GNRS.Tiles
