# Loop Together
협동/경쟁 2인 게임. 15×15 및 20×20, 노말/하드.

## 외부 접속 (Render)
1. 이 폴더의 파일을 GitHub 새 저장소에 업로드합니다 (파일이 저장소 최상위에 위치).
2. https://render.com 에 로그인하고 New > Web Service에서 저장소를 연결합니다.
3. Python 런타임, Build Command `python -m py_compile server.py`, Start Command `python server.py` 설정. 이용 가능한 요금제를 선택하고 배포합니다. 또는 render.yaml을 이용해 Blueprint를 생성할 수 있습니다.
4. 발급된 공개 HTTPS 주소를 두 사람이 열고, 한 사람이 방 생성 후 초대 링크를 공유합니다.

## 로컬 실행
Python 3에서 `python server.py` 실행 후 http://localhost:8000 접속.

## 제한
노말은 숫자의 약 75%, 하드는 약 45% 표시. 생성된 퍼즐에 해답은 존재하지만 유일해와 논리적 난이도는 검증하지 않습니다. 경쟁 모드는 상대 선 수를 표시합니다. 방은 메모리에 저장되므로 서버가 재시작하면 초기화됩니다. 무료 호스팅은 휴면/재시작이 있을 수 있습니다. 개인용이며 대규모 공개 운영을 위한 요청 제한, 방 자동 정리, 영구 저장은 없습니다. 모바일에서는 큰 보드를 가로 스크롤할 수 있습니다.
