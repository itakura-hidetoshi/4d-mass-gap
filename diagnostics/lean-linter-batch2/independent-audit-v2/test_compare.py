import copy,json,pathlib
from compare_inventory import compare
P=json.loads((pathlib.Path(__file__).parent/'pins.json').read_text())
i=4; m=P['files'][i][:-5].replace('/','.'); c=P['axiom_repair']
def row(n,ax,kind='theorem'):return {'module':m,'name':n,'kind':kind,'levels':[],'axioms':sorted(ax)}
names=[c['root'],*c['source_observed_dependent_names']]
a=[row(n,['propext',c['forbidden']]) for n in names]+[row('other'+str(j),['propext'],'theorem' if j<7 else 'def') for j in range(13)]
a=sorted(a,key=lambda x:x['name']);b=copy.deepcopy(a)
for x in b:
    if x['name'] in names:x['axioms']=['propext']
assert len(compare(a,b,P,i))==5
for change in ('new_standard','foreign','changed_type_kind','other_axiom_removed','root_kept','unknown_old_axiom'):
    aa=copy.deepcopy(a);bb=copy.deepcopy(b)
    target=next(x for x in bb if x['name']==c['root'])
    other=next(x for x in bb if x['name']=='other0')
    if change=='new_standard': target['axioms'].append('Classical.choice')
    elif change=='foreign': target['axioms'].append('bad.ax')
    elif change=='changed_type_kind': target['levels']=['u']
    elif change=='other_axiom_removed': other['axioms']=[]
    elif change=='root_kept': target['axioms'].append(c['forbidden'])
    else: next(x for x in aa if x['name']==c['root'])['axioms'].append('bad.ax')
    try: compare(aa,bb,P,i)
    except RuntimeError: continue
    raise AssertionError('accepted '+change)
print('R2 comparator positive and six negative synthetic controls passed')
