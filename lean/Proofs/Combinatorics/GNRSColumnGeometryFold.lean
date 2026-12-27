import Proofs.Combinatorics.GNRSColumnGeometryPanel

/-!
# A single edge contraction and its circulations

Retain the label x for the new vertex and isolate y. An incidence
to either endpoint becomes an incidence to x. Common-neighbor flows
are added and the flow along xy itself disappears. The two endpoints
therefore have the same total divergence before and after merging.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Spin Trace

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {x y i j : V}

/-- Contract y onto x. The graph has no loops or parallel edges. -/
def folded (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj i j := i ≠ y ∧ j ≠ y ∧ i ≠ j ∧
    (G.Adj i j ∨ (i = x ∧ G.Adj y j) ∨ (j = x ∧ G.Adj y i))
  symm := ⟨fun _ _ e => ⟨e.2.1,e.1,e.2.2.1.symm,e.2.2.2.imp Adj.symm Or.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

namespace Fold

lemma old (h : G.Adj i j) (hi : i ≠ y) (hj : j ≠ y) : (folded G x y).Adj i j :=
  ⟨hi,hj,h.ne,.inl h⟩

lemma at_center (ne : x ≠ y) (hi : i ∉ ({x,y} : Set V))
    (e : G.Adj x i ∨ G.Adj y i) : (folded G x y).Adj x i := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hi
  exact ⟨ne,hi.2,Ne.symm hi.1,e.imp_right (fun h => .inl ⟨rfl,h⟩)⟩

lemma supported (sup : Supported G S) (hx : x ∈ S) :
    Supported (folded G x y) (S \ {y}) := by
  intro i j e
  refine ⟨?_,e.1⟩
  rcases e.2.2.2 with old | ⟨eq,_⟩ | ⟨_,edge⟩
  · exact sup old
  · exact eq.symm ▸ hx
  · exact sup edge.symm

lemma excluded (ex : TwoExcluded G) (xy : G.Adj x y) : TwoExcluded (folded G x y) := by
  have h := connected_induce_union (induce_one G x).preconnected (induce_one G y).preconnected
    (show x ∈ ({x} : Set V) from rfl) (show y ∈ ({y} : Set V) from rfl) xy
  refine excluded_absorb ex {i | i ≠ y} ({x} ∪ {y}) x (.inl rfl) h ?_ (fun _ _ e => e.1) ?_
  · rintro i hi (a|b)
    · exact a
    · exact (hi b).elim
  · intro i j e
    rcases e.2.2.2 with a | ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl a
    · exact .inr (.inl ⟨a,y,.inr rfl,b⟩)
    · exact .inr (.inr ⟨a,y,.inr rfl,b⟩)

variable {c d : V → V → ℤ}

/-- The outward incidences at a vertex, ignoring the internal edge. -/
def trim (x y : V) (c : V → ℤ) := keep ({x,y} : Set V)ᶜ c

lemma trim_in (c : V → ℤ) (hi : i ∈ ({x,y} : Set V)) : trim x y c i = 0 :=
  keep_out (A := ({x,y} : Set V)ᶜ) (fun h => h hi) c

lemma trim_out (c : V → ℤ) (hi : i ∉ ({x,y} : Set V)) : trim x y c i = c i :=
  keep_in hi c

lemma mass_trim [Fintype V] (ne : x ≠ y) {f : V → ℤ} (zero : mass f = 0) :
    mass (trim x y f) = -(f x + f y) := by
  have total := congrArg mass (keep_split {x,y} f)
  have first : mass (keep {x,y} f) = f x + f y := Seam.sum_two _ ne
  rw [mass_add,first,zero] at total
  unfold trim
  omega

/-- Push an integral flow through the contraction. -/
def flow (x y : V) (c : V → V → ℤ) (i : V) : V → ℤ :=
  if i = x then trim x y (c x) + trim x y (c y)
  else if i = y then 0
  else trim x y (c i) + fun j => pulse x j * (c i x + c i y)

lemma center (x y : V) (c : V → V → ℤ) :
    flow x y c x = trim x y (c x) + trim x y (c y) := by simp [flow]

lemma isolated (ne : x ≠ y) (c : V → V → ℤ) : flow x y c y = 0 := by
  simp [flow,ne.symm]

lemma away (c : V → V → ℤ) (hi : i ∉ ({x,y} : Set V)) :
    flow x y c i = trim x y (c i) + fun j => pulse x j * (c i x + c i y) := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hi
  simp [flow,hi.1,hi.2]

lemma incoming (c : V → V → ℤ) (hi : i ∉ ({x,y} : Set V)) :
    flow x y c i x = c i x + c i y := by
  rw [away c hi,Pi.add_apply,trim_in _ (Set.mem_insert _ _)]
  simp [pulse]

lemma outgoing (c : V → V → ℤ) (hi : i ∉ ({x,y} : Set V)) :
    flow x y c x i = c x i + c y i := by
  rw [center,Pi.add_apply,trim_out _ hi,trim_out _ hi]

lemma elsewhere (c : V → V → ℤ) (hi : i ∉ ({x,y} : Set V)) (hj : j ∉ ({x,y} : Set V)) :
    flow x y c i j = c i j := by
  have ne : j ≠ x := fun h => hj (.inl h)
  rw [away c hi,Pi.add_apply,trim_out _ hj]
  simp [pulse,ne]

lemma to_isolated (ne : x ≠ y) (c : V → V → ℤ) (i : V) : flow x y c i y = 0 := by
  have hy : y ∈ ({x,y} : Set V) := by simp
  by_cases hi : i ∈ ({x,y} : Set V)
  · rcases hi with rfl | hi
    · rw [center,Pi.add_apply,trim_in _ hy,trim_in _ hy,zero_add]
    · rw [show i = y from hi,isolated ne]
      rfl
  rw [away c hi,Pi.add_apply,trim_in _ hy]
  simp [pulse,ne.symm]

variable [Fintype V]

lemma balanced_sum (ne : x ≠ y) (hc : Circulation G c) :
    mass (trim x y (c x)) + mass (trim x y (c y)) = 0 := by
  rw [mass_trim ne (hc.balance x),mass_trim ne (hc.balance y),
    hc.support x x G.irrefl,hc.support y y G.irrefl,hc.anti x y]
  ring

lemma anti (ne : x ≠ y) (hc : Circulation G c) (i j : V) :
    flow x y c i j = -flow x y c j i := by
  by_cases iy : i = y
  · subst i
    rw [isolated ne,to_isolated ne,neg_zero]
    rfl
  by_cases jy : j = y
  · subst j
    rw [isolated ne,to_isolated ne]
    simp
  by_cases ix : i = x <;> by_cases jx : j = x
  · subst i j
    rw [center,Pi.add_apply,trim_in _ (Set.mem_insert _ _),trim_in _ (Set.mem_insert _ _)]
    simp
  · subst i
    have hj : j ∉ ({x,y} : Set V) := by simp [jx,jy]
    rw [outgoing _ hj,incoming _ hj,hc.anti x j,hc.anti y j,neg_add]
  · subst j
    have hi : i ∉ ({x,y} : Set V) := by simp [ix,iy]
    rw [outgoing _ hi,incoming _ hi,hc.anti i x,hc.anti i y,neg_add]
  · have hi : i ∉ ({x,y} : Set V) := by simp [ix,iy]
    have hj : j ∉ ({x,y} : Set V) := by simp [jx,jy]
    rw [elsewhere _ hi hj,elsewhere _ hj hi,hc.anti]

lemma support (ne : x ≠ y) (hc : Circulation G c) (off : ¬ (folded G x y).Adj i j) :
    flow x y c i j = 0 := by
  have center_zero {u : V} (hu : u ∉ ({x,y} : Set V)) (bad : ¬(folded G x y).Adj x u) :
      flow x y c x u = 0 := by
    rw [outgoing _ hu,hc.support x u (fun e => bad (at_center ne hu (.inl e))),
      hc.support y u (fun e => bad (at_center ne hu (.inr e))),add_zero]
  by_cases iy : i = y
  · rw [iy,isolated ne]; rfl
  by_cases jy : j = y
  · rw [jy,to_isolated ne]
  by_cases ix : i = x <;> by_cases jx : j = x
  · subst i j
    have := anti ne hc x x
    omega
  · subst i
    exact center_zero (by simp [jx,jy]) off
  · subst j
    rw [anti ne hc,center_zero (by simp [ix,iy]) (fun h => off h.symm),neg_zero]
  · rw [elsewhere _ (by simp [ix,iy]) (by simp [jx,jy])]
    exact hc.support _ _ fun e => off (old e iy jy)

theorem circulation (ne : x ≠ y) (hc : Circulation G c) :
    Circulation (folded G x y) (flow x y c) := by
  refine ⟨anti ne hc,fun _ _ => support ne hc,?_⟩
  intro i
  change mass (flow x y c i) = 0
  by_cases hi : i ∈ ({x,y} : Set V)
  · rcases hi with rfl | hi
    · rw [center,mass_add,balanced_sum ne hc]
    · rw [show i = y from hi,isolated ne]
      simp [mass]
  rw [away c hi,mass_add,mass_trim ne (hc.balance i)]
  simp [mass,← Finset.sum_mul]

#print axioms old
#print axioms at_center
#print axioms supported
#print axioms excluded
#print axioms trim_in
#print axioms trim_out
#print axioms mass_trim
#print axioms center
#print axioms isolated
#print axioms away
#print axioms incoming
#print axioms outgoing
#print axioms elsewhere
#print axioms to_isolated
#print axioms balanced_sum
#print axioms anti
#print axioms support
#print axioms circulation

end Fold
end GNRS.Column
