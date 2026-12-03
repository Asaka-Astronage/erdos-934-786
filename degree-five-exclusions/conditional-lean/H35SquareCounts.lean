import H35Arithmetic
import H35RemainingRecipes

namespace H35Sq
open H35Arithmetic
open H35Enum hiding Shape Rep sumK row
set_option maxRecDepth 100000
structure Counts (s : Shape) (k l i : Nat → Nat) : Prop where
  population : (numbers.map k).sum=sumK s
  groups : ∀ q<10,k q≤12 ∧ numberRight (group s q) (k q)=l q ∧ fits (group s q) (k q)=true
  direction : ∀ v : Fin 5, (numbers.map (fun q => if hasDir q v.val then k q else l q)).sum+i v.val+extras s v.val=(if v.val<2 then 15 else 16)
  incident : i 0+i 1+i 2+i 3+i 4=2
  bound : ∀ v : Fin 5,i v.val≤1 ∧ i v.val+H35Sq.overlap s v.val≤capI s v.val

theorem prepared {s : Shape} {k l i : Nat → Nat} (H : Counts s k l i) :
    let xs := numbers.map (fun q => Choice.mk (k q) (gain q (k q) (l q)))
    List.Forall₂ (fun r x => x∈r) (rows s) xs ∧ (xs.map Choice.count).sum=sumK s ∧
    (totalGain xs).plus (Five.tab i)=cap s ∧ incOK s (Five.tab i)=true := by
  let c := fun q => Choice.mk (k q) (gain q (k q) (l q))
  refine ⟨?_,by simpa [List.map_map,Function.comp_def] using H.population,?_,?_⟩
  · apply aligned_map
    intro q hq
    have hq' := List.mem_range.mp hq
    obtain ⟨hk,hr,hfits⟩ := H.groups q hq'
    change c q∈(if group s q=plain then plainRows[q]! else row q (group s q))
    have he : (if group s q=plain then plainRows[q]! else row q (group s q))=row q (group s q) := by
      split <;> simp_all [plainRows,getElem!_pos,hq']
    rw [he]; apply List.mem_filterMap.mpr
    exact ⟨k q,List.mem_range.mpr (by omega),by simp [hfits,hr,c,gain]⟩
  · apply five_ext; intro v
    rw [plus_val,totalGain_at,tab_val]
    simp only [List.map_map,Function.comp_def,gain_val,cap,tab_val]
    have hh := H.direction v
    omega
  · refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr H.incident,List.all_eq_true.mpr ?_⟩
    intro v hv
    let t : Fin 5 := ⟨v,List.mem_range.mp hv⟩
    change (decide ((Five.tab i).val t.val≤1) && decide ((Five.tab i).val t.val + H35Sq.overlap s t.val≤capI s t.val))=true
    rw [tab_val i t]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (H.bound t).1,decide_eq_true (H.bound t).2⟩

def transportWord (p : PermData) (r : Rep) := (numbers.map (fun q => r.counts[q]!*32^p.2[q]!)).sum
set_option maxHeartbeats 1000000000 in
theorem digits_checked : cert.reps.all (fun r => H35Enum.cert.perms.all fun p =>
    (H35Recipe.digits p r.counts).all (·<32) && transportWord p r==word (H35Recipe.digits p r.counts))=true := by decide +kernel

theorem unpack_digits {s : Shape} {k l i : Nat → Nat} (H : Counts s k l i) (r : Fin 5) (w : Rename) (hw : validRename w=true)
    (he : transportWord H35Enum.cert.perms[w.1]! cert.reps[r.val]! =word (numbers.map k)) :
    let p := H35Enum.cert.perms[w.1]!
    p∈H35Enum.cert.perms ∧ H35Recipe.digits p cert.reps[r.val]!.counts=numbers.map k := by
  have hr : r.val<cert.reps.size := by rw [rep_count]; exact r.isLt
  have hp : w.1<H35Enum.cert.perms.size := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1).1
  have hm : H35Enum.cert.perms[w.1]!∈H35Enum.cert.perms := by simp [getElem!_pos,hp]
  have h := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp digits_checked _
    (show cert.reps[r.val]!∈cert.reps by simp [getElem!_pos,hr])) _ hm
  refine ⟨hm,H35Recipe.word_inj (by simp [H35Recipe.digits]) (fun t ht => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 t ht)) ?_ ?_⟩
  · intro t ht; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht; have := (H.groups q (List.mem_range.mp hq)).1; omega
  · exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2).symm.trans he
end H35Sq
