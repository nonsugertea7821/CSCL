import json,subprocess,sys
REPO=sys.argv[1] if len(sys.argv)>1 else '/home/user/CSCL'
def show(b,p):
    return json.loads(subprocess.check_output(['git','-C',REPO,'show',f'origin/{b}:{p}']))
AG=show('exp/ag-axis-acceptance-replay','experiments/ag_axis_acceptance_replay/results/summary.json')
AL=show('exp/al-axis-detection-grid','experiments/al_axis_detection_grid/results/al1.json')
PH=show('exp/al-axis-detection-grid','experiments/al_axis_detection_grid/results/post_hoc_merge.json')
AM=show('exp/am-strict-axis-law','experiments/am_strict_axis_law/results/summary.json')
AN=show('exp/an-axis-bearer-law','experiments/an_axis_bearer_law/results/summary.json')
ADD={'count':'a2a993b','ratio':'a2a993b','order':'a2a993b','yen':'ac8ac33','sai':'ec0cadb','cm':'ec0cadb','people':'ec0cadb','days':'ec0cadb','hours':'ec0cadb'}
AXES=['count','ratio','order','yen','sai','cm','people','days','hours']
# 併合の計測: 軸 -> 併合先（post_hoc_merge のキー）
MERGE={'hours':'hours→days','days':'days→hours','sai':'sai→cm'}
SYN={'dollar':'dollar→yen','euro':'euro→dollar'}
def mark(b): return '○' if b else '×'
rows={}
for a in AXES:
    r={}
    r['AG_necessary_pairs_last_world']=AG['control_last_world']['axes'][a]['necessary_pairs']
    r['AG_necessary_pairs']=AG[ADD[a]]['axes'][a]['necessary_pairs']  # 追加した時点の世界（手順の変更後）
    r['R1']=mark(r['AG_necessary_pairs']>0)
    al=AL['axes'][a]
    r['AL_pairs']=al['witness_pairs']; r['R2']=mark(al['witness_pairs']>0)
    for tag,S,law in (('R2s',AM,'at_axis_strict'),('R2b',AN,'at_axis_bearer')):
        d=S['AM3'][a][law]
        r[tag+'_pairs']=d['pairs']; r[tag]=mark(d['pairs']>0)
        r[tag+'_d3_na']=d['d3_na']
    for c in ('C0','C1'):
        w=al[c]['witness_d3_wrong']; nw=al[c]['witness_d3_not_wrong']; na=al[c]['witness_d3_na']
        r['AL_'+c]={'wrong':w,'not_wrong':nw,'na':na}
    # R3: 反例の組（at_axis, strict, bearer のいずれか）のうち D3 誤り>0
    def r3(c):
        w=al[c]['witness_d3_wrong']
        if w>0: return '○'
        if al['witness_pairs']==0 and AM['AM3'][a]['at_axis_strict']['pairs']==0 and AN['AM3'][a]['at_axis_bearer']['pairs']==0:
            return '×'  # どの法則でも反例の組がない
        return '—'  # 反例の組はあるが、D3 適用外
    r['R3_C0']=r3('C0'); r['R3_C1']=r3('C1')
    r['R4']='○' if (r['R1']=='○' or r['R3_C1']=='○') else ('—' if r['R3_C1']=='—' else '×')
    if a in MERGE:
        m=PH['merges'][MERGE[a]]
        r['merge']={'to':MERGE[a],'pairs':m['witness_pairs'],'C0_wrong':m['C0']['d3_wrong'],'C1_wrong':m['C1']['d3_wrong']}
        r['R5']=mark(m['C1']['d3_wrong']>0)
    else:
        r['merge']=None; r['R5']='—'
    rows[a]=r
syn={}
for a,k in SYN.items():
    m=PH['merges'][k]
    syn[a]={'merge_to':k,'pairs':m['witness_pairs'],'C0_wrong':m['C0']['d3_wrong'],'C1_wrong':m['C1']['d3_wrong'],'R5':mark(m['C1']['d3_wrong']>0)}
json.dump({'axes':rows,'synthetic':syn},open('results/summary.json','w'),ensure_ascii=False,indent=1)
L=['| 軸 | AG 必要の組（追加時点／最後の世界） | R1 | AL 反例の組 | R2 | strict | R2s | bearer | R2b | D3誤り C0/C1 | D3適用外 | R3 C0 | R3 C1 | R4 | 併合 | R5 |','|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|']
for a,r in rows.items():
    mg=f"{r['merge']['to']}: {r['merge']['pairs']}組（C0誤り{r['merge']['C0_wrong']}/C1誤り{r['merge']['C1_wrong']}）" if r['merge'] else '—'
    na=r['AL_C1']['na']
    L.append(f"| {a} | {r['AG_necessary_pairs']}／{r['AG_necessary_pairs_last_world']} | {r['R1']} | {r['AL_pairs']} | {r['R2']} | {r['R2s_pairs']} | {r['R2s']} | {r['R2b_pairs']} | {r['R2b']} | {r['AL_C0']['wrong']}/{r['AL_C1']['wrong']} | {r['R2s_d3_na']}(strict) | {r['R3_C0']} | {r['R3_C1']} | {r['R4']} | {mg} | {r['R5']} |")
L+=['','合成軸（事後の併合のみ）','','| 軸 | 併合 | 組 | C0 誤り | C1 誤り | R5 |','|---|---|---|---|---|---|']
for a,s in syn.items(): L.append(f"| {a} | {s['merge_to']} | {s['pairs']} | {s['C0_wrong']} | {s['C1_wrong']} | {s['R5']} |")
open('results/table.md','w').write('\n'.join(L)+'\n')
print('\n'.join(L))
