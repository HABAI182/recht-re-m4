"""Print the text, shell commands and outputs of an earlier session log.  usage: file maxchars"""
import json, sys
sys.stdout.reconfigure(encoding='utf-8')
m = int(sys.argv[2]); q = 0
for l in open(sys.argv[1], encoding='utf-8'):
    try: d = json.loads(l)
    except ValueError: continue
    c = (d.get('message') or {}).get('content')
    if not isinstance(c, list): continue
    for b in c:
        if b.get('type') in ('text', 'thinking'): print('##', (b.get('text') or b.get('thinking') or '')[:m*3])
        elif b.get('type') == 'tool_use': print('>>', b['name'], (b['input'].get('command') or b['input'].get('file_path') or str(b['input']))[:m//2].replace('\n', ' ; '))
        elif b.get('type') == 'tool_result':
            t = b.get('content'); t = t if isinstance(t, str) else ' '.join(x.get('text', '') for x in t or []); print('<<', t[:m] + (' ...... ' + t[-m//2:] if len(t) > 1.5*m else t[m:]))
