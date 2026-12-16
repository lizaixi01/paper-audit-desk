"""PR 守卫：data/、lean/Audit/、lean/Sub/ 由机器人推，PR 里改了就挂。确实要修数据时，把 PR 标题写成 data: 开头。
CI 用法：gh api 取标题和文件列表（见 .github/workflows/pr.yml），重跑时读到的是改过的标题。
  python3 tools/guard_pr.py "<PR 标题>" < 文件列表"""
import sys

BOT_PATHS = ('data/', 'lean/Audit/', 'lean/Sub/')


def problems(title, files):
    if title.strip().lower().startswith('data:'):
        return []
    return [f for f in files if f.startswith(BOT_PATHS)]


if __name__ == '__main__':
    bad = problems(sys.argv[1], [line.strip() for line in sys.stdin if line.strip()])
    if bad:
        sys.exit('这些文件由机器人推，PR 不能手改：\n  ' + '\n  '.join(bad[:20])
                 + '\n撤掉这些改动；确实要修数据，就把 PR 标题改成 data: 开头再重跑。')
