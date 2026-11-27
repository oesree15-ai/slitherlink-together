import json, random, secrets, time, threading, os
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from pathlib import Path
rooms={}; lock=threading.Lock()
def puzzle(n, difficulty):
    # Grow a connected polyomino without holes or diagonal pinches.
    cells={(n//2,n//2)}
    def edges(cs):
        e=set()
        for r,c in cs:
            for x in [('h',r,c),('h',r+1,c),('v',r,c),('v',r,c+1)]:
                if x in e:e.remove(x)
                else:e.add(x)
        return e
    for _ in range(n*n*5):
        if len(cells)>=int(n*n*.46):break
        r,c=random.choice(tuple(cells)); dr,dc=random.choice([(1,0),(-1,0),(0,1),(0,-1)]); p=(r+dr,c+dc)
        if p in cells or not all(0<=x<n for x in p):continue
        new=cells|{p}; es=edges(new)
        if valid_loop(es):cells=new
    es=edges(cells)
    clues = [[sum(x in es for x in [('h',r,c),('h',r+1,c),('v',r,c),('v',r,c+1)]) for c in range(n)] for r in range(n)]
    # Hide a portion of clues; hard has fewer visible clues.
    positions = [(r,c) for r in range(n) for c in range(n)]
    random.shuffle(positions)
    for r,c in positions[:int(n*n*(.55 if difficulty=="hard" else .25))]: clues[r][c]=None
    return clues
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
class Handler(BaseHTTPRequestHandler):
    def send(self,obj,status=200):
        b=json.dumps(obj).encode();self.send_response(status);self.send_header('Content-Type','application/json');self.send_header('Cache-Control','no-store');self.end_headers();self.wfile.write(b)
    def do_GET(self):
        if self.path.split('?')[0]=='/':
            b=Path(__file__).with_name('index.html').read_bytes();self.send_response(200);self.send_header('Content-Type','text/html; charset=utf-8');self.end_headers();self.wfile.write(b)
        else:self.send({},404)
    def do_POST(self):
        try:
            d=json.loads(self.rfile.read(min(int(self.headers.get('Content-Length','0')),20000))); action=self.path
            with lock:
                if action=='/create':
                    n=int(d['n']); mode=d['mode'];difficulty=d.get('difficulty','normal');assert n in (15,20) and mode in ('coop','race') and difficulty in ('normal','hard')
                    code=secrets.token_hex(3).upper();token=secrets.token_hex(16)
                    rooms[code]={'n':n,'mode':mode,'difficulty':difficulty,'clues':puzzle(n,difficulty),'players':[token],'boards':[{},{}],'start':None,'winner':None};return self.send({'code':code,'token':token})
                code=d['code'].upper(); room=rooms.get(code)
                if not room:return self.send({'error':'방을 찾을 수 없습니다.'},404)
                if action=='/join':
                    if len(room['players'])>=2:return self.send({'error':'방이 가득 찼습니다.'},409)
                    token=secrets.token_hex(16);room['players'].append(token);room['start']=time.time();return self.send({'code':code,'token':token})
                if d.get('token') not in room['players']:return self.send({'error':'접근 권한이 없습니다.'},403)
                p=room['players'].index(d['token']); idx=0 if room['mode']=='coop' else p; board=room['boards'][idx]
                if action=='/move' and room['start'] and room['winner'] is None:
                    direction,r,c=d['edge'];n=room['n'];assert direction in ('h','v') and isinstance(r,int) and isinstance(c,int) and 0<=r<n+(direction=='h') and 0<=c<n+(direction=='v')
                    state=int(d['state']);assert state in (0,1,2);k=f'{direction},{r},{c}'
                    if state:board[k]=[state,p]
                    else:board.pop(k,None)
                    if solved(board,room['clues']):room['winner']='coop' if room['mode']=='coop' else p;room['end']=time.time()
                elif action not in ('/state','/move'):return self.send({},404)
                return self.send({'n':room['n'],'difficulty':room['difficulty'],'mode':room['mode'],'clues':room['clues'],'board':board,'p':p,'count':len(room['players']),'start':room['start'],'winner':room['winner'],'elapsed':int(room.get('end',time.time())-room['start']) if room['start'] else 0,'opponent':sum(v[0]==1 for v in room['boards'][1-p].values()) if room['mode']=='race' else None})
        except Exception:self.send({'error':'잘못된 요청입니다.'},400)
if __name__=='__main__':ThreadingHTTPServer(('0.0.0.0',int(os.environ.get('PORT',8000))),Handler).serve_forever()
