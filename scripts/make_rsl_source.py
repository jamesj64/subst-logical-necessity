"""Produce standalone RSL sources from the public paper; no proof text is duplicated.

Use: python scripts/make_rsl_source.py DESTINATION [--blinded]
To typeset, put CUP-JNL-RSL.cls on the TeX search path.
"""
import argparse
from pathlib import Path
import re

def make(source, blind):
    # Fail rather than silently emitting an incomplete or identifying anonymous source.
    title = re.search(r'\\title\{\\textbf\{([^}]+)\}\}', source)[1]
    name, affiliation = re.search(r'\\author\{(.+?)\\\\\[2pt\]\\normalsize (.+?)\}', source).groups()
    abstract = re.search(r'\\begin\{abstract\}\s*\\noindent (.+?)\n\s*\\medskip', source, re.S)[1]
    keywords = re.search(r'\\emph\{Keywords:\} (.+?)\.\n', source)[1]
    msc = re.search(r'\\emph\{2020 Mathematics Subject Classification:\} (.+?)\.', source)[1].split(', ')
    definitions = source[source.index(r'\newtheorem{theorem}'):source.index(r'\title{')].strip().replace(r'\newcommand{\doi}',r'\renewcommand{\doi}')
    body = source[source.index(r'\section{Introduction}'):]
    named_link = r'The accompanying Lean~4 formalization is available at \url{https://github.com/jamesj64/subst-logical-necessity}.'
    assert body.count(named_link) == 1
    if blind:
        body = body.replace(named_link, 'The identifying repository link for the accompanying Lean~4 formalization is withheld for anonymous review.')
    author = r'\author{Anonymous}' if blind else r'\author[1]{'+name+r'\protect\affil{'+affiliation+'}}'
    mark = 'Anonymous' if blind else name
    header = r'''\PassOptionsToPackage{monochrome}{xcolor}
\documentclass{CUP-JNL-RSL}
\let\openbox\relax
\usepackage{amsthm,mathtools,enumitem,tikz}
\usetikzlibrary{arrows.meta}
\usepackage{hyperref}
\setlength{\emergencystretch}{1.5em}
\hypersetup{pdftitle={TITLE},pdfauthor={PDFAUTHOR}}
\AtBeginDocument{\hypersetup{hidelinks}}
\articletype{Research article}
\jname{The Review of Symbolic Logic}
\makeatletter
\def\@opjournalheader{\textsc{The Review of Symbolic Logic}\\Manuscript for review}
\let\@DOI\@empty
\renewcommand{\printhistory}{}
\makeatother
\copyrightline{}
'''.replace('TITLE',title).replace('PDFAUTHOR','' if blind else name)
    front = r'''\begin{document}
\begin{Frontmatter}
\title[TITLE]{TITLE}
AUTHOR
\authormark{MARK}
\amsclassification[2020 Mathematics Subject Classification]{\primary{MSC}}
\abstract{ABSTRACT}
\keywords[Key words and phrases]{KEYWORDS}
\end{Frontmatter}'''.replace('TITLE',title).replace('AUTHOR',author).replace('MARK',mark).replace('MSC',r'\sep '.join(msc)).replace('ABSTRACT',abstract).replace('KEYWORDS',keywords)
    out = header + definitions + '\n\n' + front + '\n\n' + body
    if blind:
        for token in [name, affiliation, 'jamesj64', '@gmail', 'github.com']:
            assert token.lower() not in out.lower(), token
    return out

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('destination',type=Path)
    p.add_argument('--blinded',action='store_true')
    a=p.parse_args()
    source=(Path(__file__).resolve().parents[1]/'mckinsey-paper-revised.tex').read_text('utf-8')
    a.destination.parent.mkdir(exist_ok=True,parents=True)
    a.destination.write_text(make(source,a.blinded),'utf-8',newline='\n')
