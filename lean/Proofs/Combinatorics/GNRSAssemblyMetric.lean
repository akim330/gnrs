import Proofs.Combinatorics.GNRSAssemblyTree

/-!
# Separating adhesions and the intrinsic metric of a piece

Section 7 of `Papers/gnrs-article.tex`. The ancestry relation uses
Mathlib's `Relation.ReflTransGen`. We locate every crossing of a tree
edge in its adhesion, using only running intersection. This also applies
when an edge between bag vertices is recorded in a different bag.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem Relation

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {i j a : Fin (n+1)} {x y : V} {l : V → V → ℝ}

namespace Decomposition

/-- Following zero or more parent edges from `i` reaches `a`. -/
def Below (T : Decomposition G n) (i a : Fin (n+1)) : Prop :=
  ReflTransGen (fun u v => u ≠ 0 ∧ T.parent u = v) i a

lemma Below.le (h : T.Below i a) : a ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨ne, rfl⟩ := e
    exact (T.earlier _ ne).le.trans ih

lemma below_root (T : Decomposition G n) (i : Fin (n+1)) : T.Below i 0 := by
  by_cases hi : i = 0
  · subst i
    exact .refl
  exact ReflTransGen.head ⟨hi, rfl⟩ (T.below_root (T.parent i))
termination_by i.val
decreasing_by exact T.earlier i hi

lemma input_iff (ha : a ≠ 0) :
    x ∈ T.input a ↔ x ∈ T.bag a ∧ x ∈ T.bag (T.parent a) := by
  rw [input, ite_eq_right ha]
  rfl

/-- Occurrences on opposite sides force membership on both ends of
the tree edge. Move the later occurrence up, preserving the vertex.
The first upward step across the edge finishes the argument. -/
theorem crossing {i j : Fin (n+1)} (hi : T.Below i a) (hj : ¬ T.Below j a)
    (xi : x ∈ T.bag i) (xj : x ∈ T.bag j) : x ∈ T.input a := by
  rcases lt_trichotomy j i with lt | eq | gt
  · have up := T.running lt xi xj
    have ne : i ≠ 0 := (Fin.zero_le _).trans_lt lt |>.ne'
    rcases ReflTransGen.cases_head hi with rfl | ⟨u,⟨_,rfl⟩,hu⟩
    · exact (input_iff ne).mpr ⟨xi,up⟩
    · exact crossing hu hj up xj
  · exact (hj (eq.symm ▸ hi)).elim
  · have ne : j ≠ 0 := (Fin.zero_le _).trans_lt gt |>.ne'
    have out : ¬ T.Below (T.parent j) a := fun h => hj (ReflTransGen.head ⟨ne,rfl⟩ h)
    exact crossing hi out xi (T.running gt xj xi)
termination_by i.val + j.val
decreasing_by
  · exact Nat.add_lt_add_right (T.earlier i ne) _
  · exact Nat.add_lt_add_left (T.earlier j ne) _

/-- A walk between occurrences on opposite sides visits the adhesion.
The edge cover permits changing the occurrence of an intermediate vertex
without moving it in the graph. -/
theorem visits (p : G.Walk x y) (hi : T.Below i a) (hj : ¬ T.Below j a)
    (xi : x ∈ T.bag i) (yj : y ∈ T.bag j) :
    ∃ z ∈ T.input a, z ∈ p.support := by
  induction p generalizing i with
  | nil => exact ⟨_, crossing hi hj xi yj, by simp⟩
  | cons e p ih =>
    obtain ⟨b,hx,hy⟩ := T.edge e
    by_cases hb : T.Below b a
    · obtain ⟨z,hz,mem⟩ := ih hb hy yj
      exact ⟨z,hz,by simp [mem]⟩
    · exact ⟨_,crossing hi hb xi hx,by simp⟩

/-- Some point of the adhesion realizes the exact additive splitting
of the final metric, even when joining edges have been deleted. -/
theorem split_distance [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (hi : T.Below i a) (hj : ¬ T.Below j a) (xi : x ∈ T.bag i) (yj : y ∈ T.bag j) :
    ∃ z ∈ T.input a, distance G l x y = distance G l x z + distance G l z y := by
  classical
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  obtain ⟨z,hz,mem⟩ := visits p hi hj xi yj
  refine ⟨z,hz,le_antisymm (hl.triangle gc x z y) ?_⟩
  apply (add_le_add (hl.dist_le gc (p.takeUntil z mem)) (hl.dist_le gc (p.dropUntil z mem))).trans
  rw [← Signed.cost_append, p.take_spec, distance_eq hp]

/-- From the perspective of bag `i`, bag `j` is either on the parent
side or below one of the children. Pick the incident separating edge. -/
theorem incident (T : Decomposition G n) (ne : i ≠ j) :
    ∃ a, a ≠ 0 ∧ (i = a ∨ i = T.parent a) ∧ (T.Below j a ↔ ¬ T.Below i a) := by
  by_cases h : T.Below j i
  · rcases ReflTransGen.cases_tail h with eq | ⟨a,ha,na,rfl⟩
    · exact (ne eq).elim
    · have out : ¬ T.Below (T.parent a) a := fun e =>
        (T.earlier a na).not_ge e.le
      exact ⟨a,na,.inr rfl,iff_of_true ha out⟩
  · have ni : i ≠ 0 := fun e => h (e.symm ▸ T.below_root j)
    exact ⟨i,ni,.inl rfl,iff_of_false h (not_not.mpr (.refl : T.Below i i))⟩

#print axioms Below.le
#print axioms below_root
#print axioms input_iff
#print axioms crossing
#print axioms visits
#print axioms split_distance
#print axioms incident

end Decomposition

namespace Pieces
open Decomposition
variable (P : Pieces T k)

/-- During an excursion outside bag `i`, the current vertex lies in
a region whose only possible returns to the bag are equal or adjacent
to the departure vertex `u`. -/
private def Excursion (u : T.bag i) (x : V) : Prop :=
  ∃ S : Set V, x ∈ S ∧
    (∀ v ∈ S, v ∉ T.bag i → ∀ w, G.Adj v w → w ∈ S) ∧
    ∀ z : T.bag i, z.val ∈ S → u = z ∨ (P.piece i).Adj u z

/-- A single step inside the piece needs no exterior vertices. -/
private lemma stay (u v : T.bag i) (h : u = v ∨ (P.piece i).Adj u v) :
    P.Excursion u v.val := by
  refine ⟨{v.val}, rfl, ?_, ?_⟩
  · intro x hx hn
    exact (hn ((show x = v.val from hx).symm ▸ v.property)).elim
  · intro z hz
    rwa [show z = v from Subtype.ext hz]

/-- A step recorded elsewhere enters one branch. The whole branch is
closed under graph steps away from the bag, by running intersection.
Its return vertices lie in one joining clique. -/
private lemma depart (u : T.bag i) (e : G.Adj u.val y) : P.Excursion u y := by
  obtain ⟨j,hx,hy,he⟩ := P.carries e
  by_cases eq : i = j
  · subst j
    exact P.stay u ⟨y,hy⟩ (.inr he)
  obtain ⟨a,ha,inc,side⟩ := T.incident eq
  let S : Set V := {v | ∃ b, v ∈ T.bag b ∧ (T.Below b a ↔ ¬ T.Below i a)}
  have meet {b c : Fin (n+1)} {v : V} (vb : v ∈ T.bag b) (vc : v ∈ T.bag c)
      (diff : T.Below b a ↔ ¬ T.Below c a) : v ∈ T.input a := by
    by_cases hc : T.Below c a
    · exact crossing hc (fun h => diff.mp h hc) vc vb
    · exact crossing (diff.mpr hc) hc vb vc
  refine ⟨S, ⟨j,hy,side⟩, ?_, ?_⟩
  · rintro v ⟨b,hb,bs⟩ hv w ew
    obtain ⟨c,hc,hw⟩ := T.edge ew
    refine ⟨c,hw,?_⟩
    by_contra bad
    have diff : T.Below b a ↔ ¬ T.Below c a := by tauto
    have both := (input_iff ha).mp (meet hb hc diff)
    exact hv (inc.elim (fun h => h.symm ▸ both.1) (fun h => h.symm ▸ both.2))
  · rintro z ⟨b,hb,bs⟩
    exact or_iff_not_imp_left.mpr (P.clique a ha i inc u z
      (meet hx u.property side) (meet hb z.property bs))

variable [Fintype V] (gc : G.Connected) (hl : Lengths G l)

/-- Reweight each piece edge by the final ambient distance, including
the edges restored only for the purpose of assembly. -/
def weight (G : SimpleGraph V) (l : V → V → ℝ) (S : Set V) (x y : S) : ℝ :=
  distance G l x.val y.val

include gc hl

lemma weights (i : Fin (n+1)) : Lengths (P.piece i) (weight G l (T.bag i)) :=
  ⟨fun _ _ e => hl.dist_pos gc (fun h => e.ne (Subtype.ext h)),
    fun _ _ _ => hl.dist_symm gc _ _⟩

/-- On returning, contract the excursion to one edge or erase a loop. -/
private lemma shortcut (u z : T.bag i) (h : P.Excursion u z.val) :
    ∃ p : (P.piece i).Walk u z, Signed.cost (weight G l (T.bag i)) p =
      distance G l u.val z.val := by
  obtain ⟨S,hz,_,back⟩ := h
  rcases back z hz with rfl | e
  · exact ⟨.nil, (hl.dist_zero gc _).symm⟩
  · exact ⟨.cons e .nil, add_zero _⟩

/-- While outside, charge only the distance back to the last visited
piece vertex. Upon reentry this credit pays for the shortcut. -/
private lemma compress (p : G.Walk x y) (hy : y ∈ T.bag i)
    (u : T.bag i) (h : P.Excursion u x) :
    ∃ q : (P.piece i).Walk u ⟨y,hy⟩, Signed.cost (weight G l (T.bag i)) q ≤
      distance G l u.val x + Signed.cost l p := by
  induction p generalizing u with
  | nil =>
    obtain ⟨q,hq⟩ := P.shortcut gc hl u ⟨_,hy⟩ h
    exact ⟨q,by rw [hq, Signed.cost_nil, add_zero]⟩
  | @cons x v y e p ih =>
    by_cases hx : x ∈ T.bag i
    · obtain ⟨r,hr⟩ := P.shortcut gc hl u ⟨x,hx⟩ h
      obtain ⟨q,hq⟩ := ih hy ⟨x,hx⟩ (P.depart ⟨x,hx⟩ e)
      refine ⟨r.append q, ?_⟩
      rw [Signed.cost_append, hr, Signed.cost_cons]
      exact add_le_add_right (hq.trans (add_le_add_left (hl.dist_le_edge gc e) _)) _
    · obtain ⟨S,hs,step,back⟩ := h
      obtain ⟨q,hq⟩ := ih hy u ⟨S,step x hs hx v e,step,back⟩
      refine ⟨q,hq.trans ?_⟩
      rw [Signed.cost_cons, ← add_assoc]
      exact add_le_add_left ((hl.triangle gc _ x _).trans
        (add_le_add_right (hl.dist_le_edge gc e) _)) _

/-- Compress a shortest final walk to a walk in the original piece. -/
theorem inside (u v : T.bag i) :
    ∃ q : (P.piece i).Walk u v, Signed.cost (weight G l (T.bag i)) q ≤
      distance G l u.val v.val := by
  obtain ⟨p,hp⟩ := hl.shortest gc u.val v.val
  obtain ⟨q,hq⟩ := P.compress gc hl p v.property u (P.stay u u (.inl rfl))
  rw [hl.dist_zero gc, zero_add, ← distance_eq hp] at hq
  exact ⟨q,hq⟩

include P in
omit hl [Fintype V] in
/-- The root is nonempty by coverage and the nonempty incoming
adhesions, also when the decomposition consists of a single node. -/
lemma bag_nonempty (i : Fin (n+1)) : (T.bag i).Nonempty := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨x⟩ := gc.nonempty
    obtain ⟨j,hj⟩ := T.cover x
    by_cases eq : j = 0
    · exact ⟨x,eq ▸ hj⟩
    obtain ⟨a,ha,inc,_⟩ := T.incident (Ne.symm eq)
    obtain ⟨z,hz⟩ := P.meets a ha
    have both := (input_iff ha).mp hz
    exact ⟨z,inc.elim (fun h => h.symm ▸ both.1) (fun h => h.symm ▸ both.2)⟩
  obtain ⟨z,hz⟩ := P.meets i hi
  exact ⟨z,((input_iff hi).mp hz).1⟩

theorem connected (i : Fin (n+1)) : (P.piece i).Connected := by
  obtain ⟨x,hx⟩ := P.bag_nonempty gc i
  exact { preconnected := fun u v => ⟨(P.inside gc hl u v).choose⟩, nonempty := ⟨⟨x,hx⟩⟩ }

/-- The intrinsic distance on the completed piece equals the restriction
of the final metric. The lower inequality uses only the triangle
inequality along a piece walk, so restored edges never shorten distances. -/
theorem intrinsic (u v : T.bag i) :
    distance (P.piece i) (weight G l (T.bag i)) u v = distance G l u.val v.val := by
  classical
  have hc := P.connected gc hl i
  have hw := P.weights gc hl i
  obtain ⟨p,hp⟩ := P.inside gc hl u v
  refine le_antisymm ((hw.dist_le hc p).trans hp) ?_
  obtain ⟨q,hq⟩ := hw.shortest hc u v
  rw [distance_eq hq]
  exact along_walk (d := weight G l (T.bag i)) (fun _ => hl.dist_zero gc _)
    (fun _ _ _ => hl.triangle gc _ _ _) (fun _ _ _ => le_rfl) q

#print axioms weights
#print axioms inside
#print axioms bag_nonempty
#print axioms connected
#print axioms intrinsic
end Pieces
end GNRS.Assembly
