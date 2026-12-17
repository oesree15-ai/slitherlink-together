import sqlite3, gzip, copy
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlsplit, parse_qs
import json, secrets, hashlib, time, threading, os, subprocess, tempfile, shutil, traceback
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from pathlib import Path
rooms={}; lock=threading.Lock()
gen_lock=threading.Lock()
seen=set()
GEN_DIR=None
GEN_BIN=None
GEN_SOURCE = '#include <bits/stdc++.h>\nusing namespace std; mt19937 rng(73);\nstruct C {vector<int> e; unsigned short full=0,on[4]={};};\nstruct A {int j; unsigned short a[4]={},b[4]={};};\nstruct S{vector<unsigned short>d;vector<signed char>v;int left;};\nstruct Solver{\n int n,H,E,V; vector<C> cs;vector<vector<pair<int,int>>> inc;vector<vector<A>> arcs;vector<pair<int,int>> ends;\n int h(int r,int c){return r*n+c;}int w(int r,int c){return H+r*(n+1)+c;}\n void add(vector<int> e,bool vertex){C c;c.e=e;int j=cs.size();for(int m=0;m<(1<<e.size());m++){int p=__builtin_popcount((unsigned)m);if(!vertex||p==0||p==2)c.full|=1u<<m;for(int a=0;a<(int)e.size();a++)if(m>>a&1)c.on[a]|=1u<<m;}for(int a=0;a<(int)e.size();a++)inc[e[a]].push_back({j,a});cs.push_back(c);}\n Solver(int N):n(N){H=n*(n+1);E=2*H;V=(n+1)*(n+1);inc.resize(E);ends.resize(E);for(int r=0;r<=n;r++)for(int c=0;c<=n;c++){int a=r*(n+1)+c;vector<int> e;if(c)e.push_back(h(r,c-1));if(c<n){e.push_back(h(r,c));ends[h(r,c)]={a,a+1};}if(r)e.push_back(w(r-1,c));if(r<n){e.push_back(w(r,c));ends[w(r,c)]={a,a+n+1};}add(e,true);}for(int r=0;r<n;r++)for(int c=0;c<n;c++)add({h(r,c),h(r+1,c),w(r,c),w(r,c+1)},false);arcs.resize(cs.size());for(int i=0;i<(int)cs.size();i++){map<int,vector<pair<int,int>>> ov;for(int a=0;a<(int)cs[i].e.size();a++)for(auto [j,b]:inc[cs[i].e[a]])if(i!=j)ov[j].push_back({a,b});for(auto &[j,ab]:ov)if(ab.size()==2){A x;x.j=j;for(int s=0;s<4;s++){for(int m=0;m<(1<<cs[i].e.size());m++)if(((m>>ab[0].first)&1)==(s&1)&&((m>>ab[1].first)&1)==(s>>1))x.a[s]|=1u<<m;for(int m=0;m<(1<<cs[j].e.size());m++)if(((m>>ab[0].second)&1)==(s&1)&&((m>>ab[1].second)&1)==(s>>1))x.b[s]|=1u<<m;}arcs[i].push_back(x);}}}\n S init(vector<int>const& cl){S s;s.left=E;s.v.assign(E,-1);for(auto &c:cs)s.d.push_back(c.full);for(int i=0;i<n*n;i++)if(cl[i]>=0){unsigned short m=0;for(int p=0;p<16;p++)if(__builtin_popcount((unsigned)p)==cl[i])m|=1u<<p;s.d[V+i]=m;}return s;}\n bool prop(S &s,bool pairs,int force=-1,int val=0){vector<int>q;vector<char>in(cs.size());auto push=[&](int j){if(!in[j]){in[j]=1;q.push_back(j);}};auto setedge=[&](int e,int v){if(s.v[e]>=0)return s.v[e]==v;s.v[e]=v;s.left--;for(auto [j,a]:inc[e]){auto old=s.d[j];s.d[j]&=v?cs[j].on[a]:(unsigned short)~cs[j].on[a];if(!s.d[j])return false;if(old!=s.d[j])push(j);}return true;};if(force>=0){if(!setedge(force,val))return false;}else for(int j=0;j<(int)cs.size();j++)push(j);\n for(size_t k=0;k<q.size();k++){int j=q[k];in[j]=0;auto &c=cs[j];auto d=s.d[j];if(!d)return false;for(int a=0;a<(int)c.e.size();a++){if(!(d&c.on[a])){if(!setedge(c.e[a],0))return false;}else if(!(d&~c.on[a])){if(!setedge(c.e[a],1))return false;}}if(pairs)for(auto &x:arcs[j]){unsigned short allowed=0;for(int a=0;a<4;a++)if(d&x.a[a])allowed|=x.b[a];auto old=s.d[x.j];s.d[x.j]&=allowed;if(!s.d[x.j])return false;if(old!=s.d[x.j])push(x.j);}}\n vector<int>p(V),deg(V);iota(p.begin(),p.end(),0);auto root=[&](int a){while(p[a]!=a){p[a]=p[p[a]];a=p[a];}return a;};int cycle=-1;for(int e=0;e<E;e++)if(s.v[e]==1){auto [a,b]=ends[e];deg[a]++;deg[b]++;int x=root(a),y=root(b);if(x==y)cycle=a;else p[x]=y;}if(cycle>=0){int x=root(cycle);for(int i=0;i<V;i++)if(deg[i]&&root(i)!=x)return false;for(int e=0;e<E;e++)if(s.v[e]<0&&!setedge(e,0))return false;return true;}return s.left>0;}\n int simple(vector<int>const& cl,bool pairs){auto s=init(cl);return prop(s,pairs)?s.left:-1;}\n pair<int,int> probe(vector<int>const&cl,int budget=2000, vector<signed char>* solution=nullptr){auto s=init(cl);if(!prop(s,true))return {-1,0};int steps=0,attempts=0;while(s.left){vector<int>order;for(int e=0;e<E;e++)if(s.v[e]<0)order.push_back(e);sort(order.begin(),order.end(),[&](int a,int b){auto score=[&](int e){int t=0;for(auto [j,k]:inc[e])t+=__builtin_popcount((unsigned)s.d[j]);return t;};return score(a)<score(b);});bool progress=false;for(int e:order){if(++attempts>budget)return {s.left,steps};auto a=s,b=s;bool x=prop(a,true,e,0),y=prop(b,true,e,1);if(!x&&!y)return {-1,steps};if(!x||!y){s=x?move(a):move(b);progress=true;break;}for(int f:order)if(s.v[f]<0&&a.v[f]>=0&&a.v[f]==b.v[f]){if(!prop(s,true,f,a.v[f]))return {-1,steps};progress=true;}if(progress)break;}if(!progress)return {s.left,steps};steps++;}if(solution)*solution=s.v;return {0,steps};}\n vector<int> make(){vector<int> a(n*n);a[rng()%(n*n)]=1;int area=1;auto in=[&](int r,int c){return r>=0&&c>=0&&r<n&&c<n&&a[r*n+c];};auto conn=[&](int v){vector<int>q;vector<char>seen(n*n);int count=0;for(int i=0;i<n*n;i++)if(a[i]==v){count++;if((v&&q.empty())||(!v&&(i/n==0||i/n==n-1||i%n==0||i%n==n-1))){seen[i]=1;q.push_back(i);}}for(size_t k=0;k<q.size();k++){int i=q[k],r=i/n,c=i%n;int dr[]={1,-1,0,0},dc[]={0,0,1,-1};for(int t=0;t<4;t++){int y=r+dr[t],x=c+dc[t],j=y*n+x;if(y>=0&&x>=0&&y<n&&x<n&&!seen[j]&&a[j]==v){seen[j]=1;q.push_back(j);}}}return (int)q.size()==count;};for(int t=0;t<n*n*(n>=50?18:40);t++){int i=rng()%(n*n),r=i/n,c=i%n,old=a[i];if(old&&area<n*n*.40)continue;if(!old&&area>n*n*.60)continue;int adj=in(r-1,c)+in(r+1,c)+in(r,c-1)+in(r,c+1);if(!old&&!adj)continue;if(old&&adj==4)continue;a[i]=!old;bool safe=true;for(int y=r;y<=r+1;y++)for(int x=c;x<=c+1;x++){bool b=in(y-1,x-1),d=in(y-1,x),e=in(y,x-1),f=in(y,x);if(b==f&&d==e&&b!=d)safe=false;}if(!safe||!conn(old?1:0)){a[i]=old;continue;}area+=old?-1:1;}vector<int>cl;for(int r=0;r<n;r++)for(int c=0;c<n;c++){bool b=in(r,c);cl.push_back((b!=in(r-1,c))+(b!=in(r+1,c))+(b!=in(r,c-1))+(b!=in(r,c+1)));}return cl;}\n};\n\nint main(int argc,char**argv){\n if(argc==3 && string(argv[1])=="solve"){\n  int n=atoi(argv[2]); if(n<1||n>30)return 2; string raw; if(!(cin>>raw)||raw.size()!=size_t(n*n))return 2;\n  vector<int> cl; for(char ch:raw){if(ch!=\'.\'&&(ch<\'0\'||ch>\'3\'))return 2;cl.push_back(ch==\'.\'?-1:ch-\'0\');}\n  Solver s(n);auto sol=s.init(cl);if(!s.prop(sol,true)||sol.left)return 3;for(auto v:sol.v)cout<<int(v);cout<<char(10);return 0;\n }\n if(argc!=4)return 2;\n int n=atoi(argv[1]); bool hard=string(argv[2])=="hard";\n rng.seed(stoul(argv[3])); Solver s(n);\n for(int t=0;t<120;t++){\n  auto cl=s.make(); const auto full=cl;\n  if(*max_element(cl.begin(),cl.end())>3||s.simple(cl,hard)!=0)continue;\n  vector<int> ids(n*n); iota(ids.begin(),ids.end(),0); shuffle(ids.begin(),ids.end(),rng);\n  // Both levels have a complete deterministic solution. Normal requires only\n  // single-edge clue/vertex propagation; Hard may require two-edge patterns.\n  int removed=0; for(int i:ids){int v=cl[i];cl[i]=-1;if(s.simple(cl,hard)!=0)cl[i]=v;else removed++;if(n>=50 && removed>=n*n*48/100)break;}\n  if(hard){\n   int lower=max(20,n*n/8), upper=max(lower+1,n*n/2);\n   int left=s.simple(cl,false);\n   if(left<lower)continue;\n   // Restore informative clues only if too many edges remain after basic rules.\n   while(left>upper){\n    shuffle(ids.begin(),ids.end(),rng);\n    int best=-1, bestLeft=left, tested=0;\n    for(int i:ids){if(cl[i]>=0)continue;cl[i]=full[i];int k=s.simple(cl,false);cl[i]=-1;\n      if(k>=lower&&k<bestLeft){best=i;bestLeft=k;}\n      if(++tested>=45 && best>=0)break;\n    }\n    if(best<0)break;cl[best]=full[best];left=bestLeft;\n   }\n   if(left>upper||left<lower)continue;\n   // Keep a small number of extra clues without collapsing Hard into Normal.\n   shuffle(ids.begin(),ids.end(),rng);int added=0,target=max(2,n*n/80);\n   for(int i:ids){if(cl[i]>=0)continue;cl[i]=full[i];int k=s.simple(cl,false);if(k<lower){cl[i]=-1;continue;}left=k;if(++added>=target)break;}\n   if(s.simple(cl,true)!=0||left<lower||left>upper)continue;\n  }else{\n   // Give additional starting and linking clues, rather than merely relying\n   // on an absolutely minimal clue set.\n   shuffle(ids.begin(),ids.end(),rng);int added=0,target=max(8,n*n/18);\n   for(int i:ids){if(cl[i]>=0)continue;cl[i]=full[i];if(++added>=target)break;}\n   if(s.simple(cl,false)!=0)continue;\n  }\n  auto sol=s.init(cl);if(!s.prop(sol,hard)||sol.left)continue;\n  for(int v:cl)cout<<(v<0?\'.\':char(\'0\'+v));cout<<\'\\n\';\n  for(auto v:sol.v)cout<<int(v);cout<<\'\\n\';\n  cerr<<"basic_remaining="<<s.simple(cl,false)<<" pair_remaining="<<s.simple(cl,true)<<" clues="<<count_if(cl.begin(),cl.end(),[](int v){return v>=0;})<<"\\n";\n  return 0;\n }\n return 3;\n}\n'

class GenerationError(Exception): pass

def init_generator():
    global GEN_DIR, GEN_BIN
    if GEN_BIN is not None: return
    GEN_DIR=tempfile.TemporaryDirectory(prefix='loop-generator-')
    src=Path(GEN_DIR.name)/'generator.cpp'
    src.write_text(GEN_SOURCE)
    target=Path(GEN_DIR.name)/'generator'
    compiler=shutil.which('g++')
    if not compiler: raise RuntimeError('g++ compiler missing')
    subprocess.run([compiler,'-std=c++17','-O2',str(src),'-o',str(target)],check=True,timeout=120)
    GEN_BIN=target

def canonical(grid):
    out=[]
    for g in (grid,[r[::-1] for r in grid]):
        for _ in range(4):
            out.append(''.join('.' if v is None else str(v) for row in g for v in row))
            g=[list(r) for r in zip(*g[::-1])]
    return min(out)

def puzzle(n,difficulty):
    if not gen_lock.acquire(blocking=False):
        raise GenerationError('다른 퍼즐을 생성 중입니다. 잠시 후 다시 시도해 주세요.')
    try:
        init_generator()
        deadline=time.monotonic()+45
        for _ in range(5):
            remaining=deadline-time.monotonic()
            if remaining<=0: break
            try:
                p=subprocess.run([str(GEN_BIN),str(n),difficulty,str(secrets.randbits(32))],capture_output=True,text=True,timeout=remaining,check=True)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError): break
            raw,bits=p.stdout.splitlines()
            if len(raw)!=n*n or len(bits)!=2*n*(n+1): continue
            grid=[[None if ch=='.' else int(ch) for ch in raw[r*n:(r+1)*n]] for r in range(n)]
            edges=[('h',r,c) for r in range(n+1) for c in range(n)]+[('v',r,c) for r in range(n) for c in range(n+1)]
            board={f'{d},{r},{c}':[1,0] for (d,r,c),b in zip(edges,bits) if b=='1'}
            if not solved(board,grid): continue
            key=(n,difficulty,canonical(grid))
            if key in seen: continue
            seen.add(key)
            return grid
        raise GenerationError('새 퍼즐 생성에 실패했습니다. 다시 시도해 주세요.')
    finally: gen_lock.release()

def valid_loop(es):
    adj={}
    for d,r,c in es:
        a=(r,c); b=(r,c+1) if d=='h' else (r+1,c)
        adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a)
    if not adj or any(len(v)!=2 for v in adj.values()):return False
    todo=[next(iter(adj))]; seen=set()
    while todo:
        a=todo.pop()
        if a not in seen:seen.add(a);todo.extend(adj[a])
    return len(seen)==len(adj)
def solved(board, clues):
    es={tuple([k.split(',')[0],*map(int,k.split(',')[1:])]) for k,v in board.items() if v[0]==1}
    return valid_loop(es) and all(sum(x in es for x in [('h',r,c),('h',r+1,c),('v',r,c),('v',r,c+1)])==v for r,row in enumerate(clues) for c,v in enumerate(row) if v is not None)
def check_marks(room, board):
    # Return adjacent cell indices only; never transmit the solution.
    if not board:return 'clear', []
    if 'checkSolution' not in room:
        n=room['n'];clues=room['clues']
        raw=''.join('.' if v is None else str(v) for row in clues for v in row)
        try:
            init_generator()
            result=subprocess.run([str(GEN_BIN),'solve',str(n)],input=raw+'\n',capture_output=True,text=True,timeout=3,check=True)
            bits=result.stdout.strip()
            if len(bits)!=2*n*(n+1) or set(bits)-{'0','1'}:return 'unavailable', []
            edges=[f'h,{r},{c}' for r in range(n+1) for c in range(n)]+[f'v,{r},{c}' for r in range(n) for c in range(n+1)]
            solution={k for k,b in zip(edges,bits) if b=='1'}
            if not solved({k:[1,0] for k in solution},clues):return 'unavailable', []
            room['checkSolution']=solution
        except (OSError,subprocess.SubprocessError,RuntimeError):
            return 'unavailable', []
    solution=room['checkSolution']
    n=room['n'];cells=set()
    for k,v in board.items():
        if (v[0]==1)==(k in solution):continue
        direction,r,c=k.split(',');r=int(r);c=int(c)
        for y,x in ([(r-1,c),(r,c)] if direction=='h' else [(r,c-1),(r,c)]):
            if 0<=y<n and 0<=x<n:cells.add(y*n+x)
    return ('wrong' if cells else 'clear'),sorted(cells)

# Fixed player slots keep colors and race boards stable across reconnects.
OFFLINE_AFTER=60

def active_count(room,now):
    return sum(x is not None and x['active'] and now-x['seen']<OFFLINE_AFTER for x in room['players'])

def player_active(x,now):
    return x is not None and x['active'] and now-x['seen']<OFFLINE_AFTER

def new_player(client,now):
    return {'client':client,'token':secrets.token_hex(16),'seen':now,'active':True,'undo':[],'redo':[],'requests':{}}

def client_id(d):
    c=d.get('client')
    return c if isinstance(c,str) and 16<=len(c)<=128 else None

def authenticated_slot(room,d):
    # A reconnect must prove ownership of its original token. Never choose a
    # different slot based on a browser ID when a token is missing or stale.
    tok=d.get('token')
    if not isinstance(tok,str) or not tok:return None
    p=next((i for i,x in enumerate(room['players']) if x and x['token']==tok),None)
    if p is None:return None
    if 'p' in d and (type(d['p']) is not int or d['p']!=p):return None
    c=client_id(d)
    if 'client' in d and (not c or room['players'][p]['client']!=c):return None
    return p

def session_info(code,player,p):
    return {'code':code,'token':player['token'],'p':p,'version':39}

# History is private to each player; logical revision IDs protect against
# undoing another player's subsequent edits on the same edge or cell.
HISTORY_LIMIT=150
# Fill codes: 1/2 legacy colors, 3 translucent red, 4 eye marker, 5..19 legacy stamps (rendered as eye in V36).
FILL_MAX=19

def history_state(room,idx,kind):
    return (room['boards'][idx] if kind=='edge' else room['fills'][idx],room['revisions'][idx])

def author(player):
    # Stable across reconnects and browser backup restore; never expose authentication tokens.
    return hashlib.sha256(('loop-author:'+ (player['client'] or player['token'])).encode()).hexdigest()[:32]

def owners(room,idx):
    return room.setdefault('owners',[{} for _ in room['boards']])[idx]

def write_mark(room,idx,kind,key,value,revision,owner=None):
    marks,revs=history_state(room,idx,kind)
    if value is None: marks.pop(key,None)
    else: marks[key]=value
    rk=(kind,key)
    if value is not None and owner is not None: owners(room,idx)[rk]=owner
    else: owners(room,idx).pop(rk,None)
    if revision: revs[rk]=revision
    else: revs.pop(rk,None)

def record(room,idx,player,edits,clear=False):
    changes=[]
    # Multiple writes to one location in a request collapse to its last value.
    for (kind,key),value in edits.items():
        marks,revs=history_state(room,idx,kind)
        before=marks.get(key)
        if before==value: continue
        oldrev=revs.get((kind,key),0)
        room['serial']+=1; newrev=room['serial']
        before_owner=owners(room,idx).get((kind,key))
        after_owner=author(player) if value is not None else None
        changes.append((kind,key,before,oldrev,value,newrev,before_owner,after_owner))
        write_mark(room,idx,kind,key,value,newrev,after_owner)
    if changes:
        player['undo'].append({'changes':changes,'clear':clear})
        del player['undo'][:-HISTORY_LIMIT]
        player['redo'].clear()
    if clear: room['epochs'][idx]+=1

def replay_history(room,idx,player,undo):
    source=player['undo' if undo else 'redo']; target=player['redo' if undo else 'undo']
    skipped=0
    while source:
        item=source.pop(); applied=[]
        for change in item['changes']:
            kind,key,before,oldrev,after,newrev,before_owner,after_owner=change
            _,revs=history_state(room,idx,kind)
            expected=newrev if undo else oldrev
            if revs.get((kind,key),0)!=expected:
                skipped+=1; continue
            write_mark(room,idx,kind,key,before if undo else after,oldrev if undo else newrev,before_owner if undo else after_owner)
            applied.append(change)
        if applied:
            target.append({'changes':applied,'clear':item['clear']})
            del target[:-HISTORY_LIMIT]
            if item['clear']: room['epochs'][idx]+=1
            return '친구가 이후 수정한 표시는 유지했어요.' if skipped else ''
    return '친구가 이후 수정한 표시는 유지했어요.' if skipped else ''

def contribution(room):
    if room['mode'] != 'coop': return None
    rows=[{'p':i,'lines':0,'crosses':0} for i in range(room['capacity'])]
    former={'lines':0,'crosses':0}
    by_author={author(x):rows[i] for i,x in enumerate(room['players']) if x is not None}
    mark_owners=owners(room,0)
    total=0
    for key,value in room['boards'][0].items():
        if value[0] not in (1,2): continue
        row=by_author.get(mark_owners.get(('edge',key)),former)
        row['lines' if value[0]==1 else 'crosses']+=1
        total+=1
    for row in rows+[former]:
        row['total']=row['lines']+row['crosses']
        row['percent']=round(row['total']*100/total,1) if total else 0
    return {'total':total,'players':rows,'former':former}

def view(room,p,now):
    idx=0 if room['mode']=='coop' else p
    count=active_count(room,now)
    return {'version':39,'n':room['n'],'difficulty':room['difficulty'],'mode':room['mode'],'capacity':room['capacity'],
            'clues':room['clues'] if room['start'] else [[None]*room['n'] for _ in range(room['n'])],
            'board':room['boards'][idx],'fills':room['fills'][idx],
            'owners':{kind:{k:a for (t,k),a in owners(room,idx).items() if t==kind} for kind in ('edge','fill')},'myOwner':author(room['players'][p]),'epoch':room['epochs'][idx],'p':p,'count':count,
            'start':room['start'],'winner':room['winner'],'round':room.get('round',1),
            'emergency':dict(room['emergency']) if room.get('emergency',{}).get('until',0)>now else None,
            'emergencyCooldown':max(0,room.get('emergency',{}).get('at',0)+12-now),
            'rematchReady':sorted(room.get('ready',set())),'rematchGenerating':room.get('generating',False),
            'rematchSeconds':max(0,int(room['readyDeadline']-now+0.999)) if room.get('readyDeadline') is not None else None,
            'rematchError':room.get('rematchError',''),'rankEligible':room.get('rankEligible',True),'rankError':room.get('rankError',False),'rankPending':room.get('rankPending',False),
            'canUndo':bool(room['players'][p]['undo']),'canRedo':bool(room['players'][p]['redo']),
            'canPlay':bool(room['start'] and room['winner'] is None and (room['mode']=='coop' or count==room['capacity'])),
            'elapsed':int(room.get('end',now)-room['start']) if room['start'] else 0,
            'contribution':contribution(room),
            'participants':[{'p':i,'active':player_active(x,now),'joined':x is not None} for i,x in enumerate(room['players'])],
            'opponents':[{'p':i,'lines':sum(v[0]==1 for v in room['boards'][i].values()),'active':player_active(x,now)} for i,x in enumerate(room['players']) if i!=p and x is not None] if room['mode']=='race' else []}

# Supabase is the authoritative store when DATABASE_URL is set. No silent
# fallback on connection failure: temporary records must not look permanent.
DATABASE_URL=os.environ.get('DATABASE_URL','').strip()
RANK_DB=os.environ.get('LEADERBOARD_DB',str(Path(__file__).with_name('leaderboard.sqlite3')))
RANK_EXECUTOR=ThreadPoolExecutor(max_workers=1,thread_name_prefix='rank-save')
RANK_LOCK=threading.Lock()
RANK_CACHE={}
RANK_SCHEMA_READY=False
RANK_TABLE='loop_private.records' if DATABASE_URL else 'records'

def rank_connection():
    if DATABASE_URL:
        import psycopg
        db=psycopg.connect(DATABASE_URL,connect_timeout=5,sslmode='require')
    else:
        db=sqlite3.connect(RANK_DB,timeout=2)
    try:
        if DATABASE_URL:
            db.execute("SET statement_timeout = '5s'")
            db.execute("SET lock_timeout = '3s'")
        return db
    except Exception:
        db.close();raise

def rank_schema(db):
    global RANK_SCHEMA_READY
    if RANK_SCHEMA_READY:return
    if DATABASE_URL:
        db.execute('CREATE SCHEMA IF NOT EXISTS loop_private')
    db.execute(f'CREATE TABLE IF NOT EXISTS {RANK_TABLE} (id TEXT PRIMARY KEY, mode TEXT NOT NULL, n INTEGER NOT NULL, difficulty TEXT NOT NULL, elapsed_ms BIGINT NOT NULL, participants INTEGER NOT NULL, finished BIGINT NOT NULL)')
    db.execute(f'CREATE INDEX IF NOT EXISTS rank_order ON {RANK_TABLE}(mode,n,difficulty,elapsed_ms,finished)')
    if DATABASE_URL:
        db.execute(f'ALTER TABLE {RANK_TABLE} ENABLE ROW LEVEL SECURITY')
    db.commit()
    RANK_SCHEMA_READY=True

def rank_write(entry):
    with RANK_LOCK:
        db=rank_connection()
        try:
            rank_schema(db)
            marker='%s' if DATABASE_URL else '?'
            db.execute(f'INSERT INTO {RANK_TABLE} (id,mode,n,difficulty,elapsed_ms,participants,finished) VALUES ({",".join([marker]*7)}) ON CONFLICT(id) DO NOTHING',entry)
            db.commit()
            RANK_CACHE.pop(tuple(entry[1:4]),None)
        finally:db.close()

def rank_save_job(room,round_no,entry):
    # Retries reuse the same ID, so an ambiguous commit cannot duplicate a record.
    ok=False
    for attempt in range(3):
        try:
            rank_write(entry);ok=True;break
        except Exception as exc:
            # Never log exception text: a connection error can contain credentials.
            print('Leaderboard write failed:',type(exc).__name__,flush=True)
            if attempt<2:time.sleep(2**attempt)
    with lock:
        if room.get('round',1)==round_no:
            room['rankPending']=False
            room['rankError']=not ok

def save_rank(room,now):
    if not room.get('rankEligible',True):return
    entry=(secrets.token_hex(16),room['mode'],room['n'],room['difficulty'],max(0,int((now-room['start'])*1000)),len(room.get('roundPlayers',set())) or 1,int(now))
    room['rankPending']=True
    RANK_EXECUTOR.submit(rank_save_job,room,room.get('round',1),entry)

def read_rank(mode,n,difficulty):
    assert mode in ('coop','race') and difficulty in ('normal','hard') and (n in (15,20,25,30) or (n==10 and mode=='race' and difficulty=='normal'))
    key=(mode,n,difficulty)
    with RANK_LOCK:
        cached=RANK_CACHE.get(key)
        if cached and time.monotonic()-cached[0]<60:return cached[1]
        db=rank_connection()
        try:
            rank_schema(db)
            marker='%s' if DATABASE_URL else '?'
            rows=db.execute(f'SELECT elapsed_ms,participants,finished FROM {RANK_TABLE} WHERE mode={marker} AND n={marker} AND difficulty={marker} ORDER BY elapsed_ms,finished,id LIMIT 3',key).fetchall()
            result={'records':[{'elapsed':ms//1000,'participants':count,'finished':date} for ms,count,date in rows], 'storage':'supabase' if DATABASE_URL else 'local'}
            RANK_CACHE[key]=(time.monotonic(),result)
            return result
        finally:db.close()

def rank_status():
    if not DATABASE_URL:return {'configured':False,'connected':False,'storage':'local'}
    with RANK_LOCK:
        db=rank_connection()
        try:
            rank_schema(db)
            count=db.execute(f'SELECT COUNT(*) FROM {RANK_TABLE}').fetchone()[0]
            return {'configured':True,'connected':True,'storage':'supabase','records':count}
        finally:db.close()

def finish_if_solved(room,p,now):
    if room['start'] and room['winner'] is None:
        idx=0 if room['mode']=='coop' else p
        if solved(room['boards'][idx],room['clues']):
            room['winner']='coop' if room['mode']=='coop' else p
            room['end']=now
            save_rank(room,now)
    return room['winner'] is not None

# The server owns the countdown so closing the result dialog does not stop it.
REMATCH_WAIT=30

def schedule_rematch(code,room,delay):
    # Called with lock held; superseded timers cannot start another round.
    old=room.pop('readyTimer',None)
    if old:old.cancel()
    marker=object();room['readyMarker']=marker
    room['readyDeadline']=time.time()+delay
    room.pop('rematchError',None)
    timer=threading.Timer(delay,run_rematch,args=(code,room,room.get('round',1),marker))
    timer.daemon=True;room['readyTimer']=timer;timer.start()

def run_rematch(code,room,round_no,marker):
    with lock:
        if rooms.get(code) is not room or room.get('round',1)!=round_no or room.get('readyMarker') is not marker or room['winner'] is None or room.get('generating'):return
        room.pop('readyTimer',None);room.pop('readyDeadline',None);room.pop('readyMarker',None)
        if not room.get('ready'):return
        room['generating']=True;n=room['n'];difficulty=room['difficulty']
    try:
        clues=puzzle(n,difficulty)
    except GenerationError as e:
        with lock:
            room['generating']=False
            if rooms.get(code) is room and room.get('ready'):
                schedule_rematch(code,room,5)
                room['rematchError']='퍼즐 생성 지연 · 자동 재시도 중'
        return
    except Exception:
        traceback.print_exc()
        with lock:
            room['generating']=False;room['rematchError']='퍼즐 생성 실패 · 준비완료를 다시 눌러 주세요.'
        return
    with lock:
        if rooms.get(code) is not room or room.get('round',1)!=round_no:return
        now=time.time();room['generating']=False;room['ready']=set();room['round']=round_no+1
        room.pop('rematchError',None)
        room['clues']=clues;room.pop('checkSolution',None);room['boards']=[{} for _ in room['players']];room['fills']=[{} for _ in room['players']];room['owners']=[{} for _ in room['players']]
        room['epochs']=[e+1 for e in room['epochs']];room['revisions']=[{} for _ in room['players']];room['serial']=0
        for x in room['players']:
            if x:x['undo'].clear();x['redo'].clear();x['requests'].clear()
        room['winner']=None;room.pop('end',None);room.pop('emergency',None)
        room['rankEligible']=True;room.pop('rankError',None);room.pop('rankPending',None);room['roundPlayers']={i for i,x in enumerate(room['players']) if player_active(x,now)}
        # Keep the existing race rule: clues remain hidden until everyone is connected.
        room['start']=now if room['mode']=='coop' or active_count(room,now)==room['capacity'] else None

# Each authenticated player has one acknowledged snapshot. A missing or stale
# acknowledgement (lost response, another tab, reload) always receives a full view.
def sync_view(player,base,obj):
    current=copy.deepcopy(obj)
    old=player.get('_sync_snapshot')
    revision=secrets.token_hex(8)
    player['_sync_snapshot']=(revision,current)
    full={**current,'syncRevision':revision}
    if not old or base!=old[0]:return full
    previous=old[1]
    before={'board':previous['board'],'fills':previous['fills'],**{'owner_'+k:v for k,v in previous['owners'].items()}}
    after={'board':current['board'],'fills':current['fills'],**{'owner_'+k:v for k,v in current['owners'].items()}}
    maps={}
    for k,b in after.items():
        a=before[k];change={key:v for key,v in b.items() if key not in a or a[key]!=v}
        change.update({key:None for key in a if key not in b})
        if change:maps[k]=change
    skip={'board','fills','owners'}
    changes={k:v for k,v in current.items() if k not in skip and (k not in previous or previous[k]!=v)}
    removed=[k for k in previous if k not in current and k not in skip]
    delta={'syncBase':base,'syncRevision':revision,'p':current['p'],'changes':changes,'maps':maps,'removed':removed}
    # A wipe or round transition can be smaller as a full snapshot.
    return delta if len(json.dumps(delta,separators=(',',':')))<len(json.dumps(full,separators=(',',':'))) else full

class Handler(BaseHTTPRequestHandler):
    def _write(self,b,status,content_type):
        try:
            compressed=False
            if len(b)>=256 and 'gzip' in self.headers.get('Accept-Encoding','').lower():
                z=gzip.compress(b,compresslevel=3)
                if len(z)<len(b):b=z;compressed=True
            self.send_response(status)
            self.send_header('Vary','Accept-Encoding')
            if compressed:self.send_header('Content-Encoding','gzip')
            self.send_header('Content-Type',content_type)
            self.send_header('Cache-Control','no-store')
            self.send_header('Content-Length',str(len(b)))
            self.end_headers()
            self.wfile.write(b)
        except (BrokenPipeError,ConnectionResetError,ConnectionAbortedError,TimeoutError):
            # The client went away. Never send another response on a dead socket.
            self.close_connection=True
    def send(self,obj,status=200):
        # Serialize a stable snapshot while holding the room lock; write after release.
        context=getattr(self,'_sync_context',None)
        if status==200 and context is not None and 'board' in obj and 'owners' in obj:
            obj=sync_view(*context,obj)
        self._response=(json.dumps(obj,separators=(',',':'),ensure_ascii=False).encode(),status,'application/json; charset=utf-8')
    def do_GET(self):
        if self.path.split('?')[0]=='/version':
            self._write(b'{"version":39}',200,'application/json')
        elif self.path.split('?')[0]=='/db-status':
            try:self._write(json.dumps(rank_status()).encode(),200,'application/json')
            except Exception as exc:
                print('Leaderboard status failed:',type(exc).__name__,flush=True)
                self._write(b'{"configured":true,"connected":false,"storage":"supabase"}',503,'application/json')
        elif self.path.split('?')[0]=='/leaderboard':
            try:
                q=parse_qs(urlsplit(self.path).query);result=read_rank(q['mode'][0],int(q['n'][0]),q['difficulty'][0]);self._write(json.dumps(result).encode(),200,'application/json')
            except (AssertionError,ValueError,KeyError,IndexError):self._write(b'{}',400,'application/json')
            except Exception as exc:
                print('Leaderboard read failed:',type(exc).__name__,flush=True);self._write(b'{}',503,'application/json')
        elif self.path.split('?')[0]=='/':
            self._write(Path(__file__).with_name('index.html').read_bytes(),200,'text/html; charset=utf-8')
        else:self._write(b'{}',404,'application/json')
    def do_POST(self):
        self._response=None
        self._sync_context=None
        self._post()
        if self._response is not None:self._write(*self._response)
    def restore(self,d):
        b=d['backup'];n=b['n'];capacity=b['capacity'];difficulty=b['difficulty'];p=b['p'];clues=b['clues']
        assert b['mode']=='coop' and type(n) is int and n in (15,20,25,30) and type(capacity) is int and capacity in (2,3,4,5,6,7)
        assert type(p) is int and 0<=p<capacity and difficulty in ('normal','hard')
        assert isinstance(clues,list) and len(clues)==n and all(isinstance(row,list) and len(row)==n and all(v is None or type(v) is int and 0<=v<=3 for v in row) for row in clues)
        assert any(v is not None for row in clues for v in row)
        board={};fills={}
        assert isinstance(b['board'],dict) and len(b['board'])<=2*n*(n+1)
        for k,v in b['board'].items():
            dr,r,c=k.split(',');r=int(r);c=int(c)
            assert dr in ('h','v') and 0<=r<n+(dr=='h') and 0<=c<n+(dr=='v') and k==f'{dr},{r},{c}'
            assert isinstance(v,list) and len(v) in (2,3) and type(v[0]) is int and v[0] in (1,2) and type(v[1]) is int and 0<=v[1]<capacity
            assert len(v)==2 or v[2] is True
            board[k]=v
        assert isinstance(b['fills'],dict) and len(b['fills'])<=n*n
        for k,v in b['fills'].items():
            r,c=map(int,k.split(','));assert 0<=r<n and 0<=c<n and k==f'{r},{c}' and type(v) is int and 1<=v<=FILL_MAX
            fills[k]=v
        restored_owners={}
        raw_owners=b.get('owners',{})
        if isinstance(raw_owners,dict):
            for kind,marks in [('edge',board),('fill',fills)]:
                entries=raw_owners.get(kind,{})
                if not isinstance(entries,dict):continue
                for k,a in entries.items():
                    if k in marks and isinstance(a,str) and len(a)==32 and all(c in '0123456789abcdef' for c in a):
                        restored_owners[kind,k]=a
        elapsed=b.get('elapsed',0);assert type(elapsed) is int and 0<=elapsed<=31536000
        with lock:
            now=time.time();code=secrets.token_hex(3).upper();player=new_player(client_id(d),now)
            while code in rooms:code=secrets.token_hex(3).upper()
            slots=[None]*capacity;slots[p]=player
            room={'n':n,'mode':'coop','difficulty':difficulty,'clues':clues,'capacity':capacity,'players':slots,'boards':[board]+[{} for _ in range(capacity-1)],'fills':[fills]+[{} for _ in range(capacity-1)],'owners':[restored_owners]+[{} for _ in range(capacity-1)],'epochs':[0]*capacity,'revisions':[{} for _ in range(capacity)],'serial':0,'start':now-elapsed,'winner':None,'rankEligible':False,'roundPlayers':{p}}
            if solved(board,clues):room['winner']='coop';room['end']=now
            rooms[code]=room
            return self.send(session_info(code,player,p))
    def rematch(self,d):
        code=d['code'].upper()
        with lock:
            room=rooms.get(code)
            if not room:return self.send({'error':'방을 찾을 수 없습니다.'},404)
            p=authenticated_slot(room,d)
            if p is None:return self.send({'error':'접근 권한이 없습니다.'},403)
            now=time.time();player=room['players'][p];player['seen']=now;player['active']=True
            if isinstance(d.get('syncBase'),str):self._sync_context=(player,d['syncBase'])
            if d.get('round')!=room.get('round',1) or room['winner'] is None or room.get('generating'):
                return self.send(view(room,p,now))
            ready=room.setdefault('ready',set())
            newly_ready=p not in ready
            ready.add(p)
            active={i for i,x in enumerate(room['players']) if player_active(x,now)}
            required=set(range(room['capacity'])) if room['mode']=='race' else active
            if required.issubset(ready & active):
                schedule_rematch(code,room,0)
            elif newly_ready or room.get('readyDeadline') is None:
                schedule_rematch(code,room,REMATCH_WAIT)
            return self.send(view(room,p,now))

    def _post(self):
        try:
            length=int(self.headers.get('Content-Length','0'))
            if not 0<length<=(1048576 if self.path.split('?')[0]=='/restore' else 65536):return self.send({'error':'요청 크기가 올바르지 않습니다.'},400)
            d=json.loads(self.rfile.read(length)); action=self.path.split('?')[0]
            if action=='/rematch':return self.rematch(d)
            if action=='/restore':
                return self.restore(d)
            if action=='/create':
                n=int(d['n']); mode=d['mode'];difficulty=d.get('difficulty','normal')
                capacity=d.get('capacity',2)
                assert type(capacity) is int and capacity in (2,3,4,5,6,7)
                assert mode in ('coop','race') and difficulty in ('normal','hard')
                assert n in (15,20,25,30) or (n==10 and mode=='race' and difficulty=='normal')
                clues=puzzle(n,difficulty)
                with lock:
                    now=time.time();code=secrets.token_hex(3).upper();player=new_player(client_id(d),now)
                    while code in rooms: code=secrets.token_hex(3).upper()
                    rooms[code]={'n':n,'mode':mode,'difficulty':difficulty,'clues':clues,'capacity':capacity,'players':[player]+[None]*(capacity-1),'boards':[{} for _ in range(capacity)],'fills':[{} for _ in range(capacity)],'epochs':[0]*capacity,'revisions':[{} for _ in range(capacity)],'serial':0,'start':now if mode=='coop' else None,'winner':None,'roundPlayers':{0}}
                return self.send(session_info(code,player,0))
            with lock:
                now=time.time();code=d['code'].upper();room=rooms.get(code)
                if not room:return self.send({'error':'방을 찾을 수 없습니다.'},404)
                if action=='/join':
                    c=client_id(d);tok=d.get('token')
                    # A supplied token is authoritative; never silently assign a new color.
                    if tok:
                        p=authenticated_slot(room,d)
                        if p is None:return self.send({'error':'기존 색상 인증이 일치하지 않습니다. 다른 색상으로 자동 배정하지 않습니다.'},403)
                    else:
                        if not c:return self.send({'error':'브라우저 식별 정보가 없습니다. 새로고침해 주세요.'},400)
                        if any(x and x['client']==c for x in room['players']):
                            return self.send({'error':'이 브라우저에 이미 배정된 색상이 있습니다. 원래 접속했던 브라우저의 저장된 방 정보로 복귀해 주세요.'},409)
                        p=None
                    if p is None:
                        p=next((i for i,x in enumerate(room['players']) if x is None),None)
                        if p is None:return self.send({'error':'모든 색상 자리가 기존 참가자에게 배정되어 있습니다. 같은 브라우저에서 복귀하거나 새 방을 만들어 주세요.'},409)
                        if room['mode']=='race' and room['start']:
                            return self.send({'error':'이미 시작한 경쟁전은 기존 참가자만 복귀할 수 있어요. 새 방을 만들어 주세요.'},409)
                        room['players'][p]=new_player(c,now)
                        room.get('ready',set()).discard(p)
                    player=room['players'][p];player['seen']=now;player['active']=True
                    if room['winner'] is None:room.setdefault('roundPlayers',set()).add(p)
                    if room['mode']=='race' and not room['start'] and active_count(room,now)==room['capacity']:room['start']=now
                    return self.send(session_info(code,player,p))
                p=authenticated_slot(room,d)
                if p is None:return self.send({'error':'접근 권한이 없습니다.'},403)
                player=room['players'][p]
                if isinstance(d.get('syncBase'),str):self._sync_context=(player,d['syncBase'])
                if action=='/leave':
                    room.get('ready',set()).discard(p)
                    # Reserve the slot and color for the same browser for the room lifetime.
                    player['active']=False
                    return self.send({'ok':True})
                if action not in ('/state','/move','/clear','/clearMine','/fill','/undo','/redo','/check','/emergency','/clearMyShared'):return self.send({},404)
                player['seen']=now;player['active']=True
                if room['winner'] is None:room.setdefault('roundPlayers',set()).add(p)
                if room['mode']=='race' and not room['start'] and active_count(room,now)==room['capacity']:room['start']=now
                if action=='/emergency':
                    if now-room.get('emergency',{}).get('at',0)>=12:
                        room['emergency']={'id':secrets.token_hex(8),'p':p,'at':now,'until':now+5}
                    return self.send(view(room,p,now))
                idx=0 if room['mode']=='coop' else p;board=room['boards'][idx]
                can_play=room['start'] and room['winner'] is None and (room['mode']=='coop' or active_count(room,now)==room['capacity'])
                notice=''
                # A retried request must not replay an undo or duplicate history.
                request_id=d.get('requestId')
                mutating=action in ('/move','/clear','/clearMine','/clearMyShared','/fill','/undo','/redo')
                if mutating and request_id is not None:
                    assert isinstance(request_id,str) and len(request_id)<=100
                    if request_id in player['requests']:
                        return self.send(view(room,p,now))
                if mutating and can_play and d.get('epoch')==room['epochs'][idx]:
                    if action in ('/undo','/redo'):
                        notice=replay_history(room,idx,player,action=='/undo')
                    elif action=='/clear':
                        edits={('edge',k):None for k in board}
                        edits.update({('fill',k):None for k in room['fills'][idx]})
                        record(room,idx,player,edits,clear=True)
                    elif action=='/clearMine':
                        # Delete only marks whose last writer is this player. Slot reuse
                        # does not transfer ownership. The entire batch is undoable.
                        if room['mode']=='race':
                            edits={('edge',k):None for k in board}
                            edits.update({('fill',k):None for k in room['fills'][idx]})
                        else:
                            edits={(kind,k):None for (kind,k),a in owners(room,idx).items() if a==author(player)}
                        record(room,idx,player,edits)
                        if not edits: notice='내가 표시한 내용이 없어요.'
                    elif action=='/clearMyShared':
                        assert room['mode']=='coop'
                        mine=author(player)
                        edits={('edge',k):None for k,v in board.items() if len(v)==3 and v[2] is True and owners(room,idx).get(('edge',k))==mine}
                        record(room,idx,player,edits)
                        if not edits: notice='내 공용 표시가 없어요.'
                    elif action=='/fill':
                        cells=d['cells'];n=room['n'];assert isinstance(cells,list) and len(cells)<=n*n
                        edits={}
                        for cell in cells:
                            r,c,value=cell
                            assert type(r) is int and type(c) is int and type(value) is int and 0<=r<n and 0<=c<n and 0<=value<=FILL_MAX
                            edits['fill',f'{r},{c}']=value or None
                        record(room,idx,player,edits)
                    else:
                        direction,r,c=d['edge'];n=room['n'];assert direction in ('h','v') and type(r) is int and type(c) is int and 0<=r<n+(direction=='h') and 0<=c<n+(direction=='v')
                        state=int(d['state']);assert state in (0,1,2);k=f'{direction},{r},{c}'
                        shared=d.get('shared',False) is True and room['mode']=='coop' and state in (1,2)
                        record(room,idx,player,{('edge',k):([state,p,True] if shared else [state,p]) if state else None})
                    if request_id is not None:
                        player['requests'][request_id]=True
                        while len(player['requests'])>1024:player['requests'].pop(next(iter(player['requests'])))
                    if action!='/fill':finish_if_solved(room,p,now)
                if action in ('/state','/check'):
                    finish_if_solved(room,p,now)
                result=view(room,p,now)
                if action=='/check' and room['start'] and room['winner'] is None:
                    result['checkStatus'],result['checkCells']=check_marks(room,board)
                if notice:result['notice']=notice
                return self.send(result)
        except GenerationError as e:self.send({'error':str(e)},503)
        except (BrokenPipeError,ConnectionResetError,ConnectionAbortedError,TimeoutError):
            self.close_connection=True
        except (ValueError,KeyError,TypeError,AssertionError):self.send({'error':'잘못된 요청입니다.'},400)
        except Exception:
            traceback.print_exc()
            self.send({'error':'서버 내부 오류입니다. 다시 연결해 주세요.'},500)
if __name__=='__main__':
    init_generator()
    ThreadingHTTPServer(('0.0.0.0',int(os.environ.get('PORT',8000))),Handler).serve_forever()
