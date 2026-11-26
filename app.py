"""Brand Name Lab — candidate generation and preliminary screening.
Run: pip install -r requirements.txt && streamlit run app.py
"""
import csv
import json
import uuid
from pathlib import Path
import io
import os
import random
import re
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from collections import Counter
import string
from difflib import SequenceMatcher
from urllib.parse import quote

import requests
import streamlit as st

st.set_page_config(page_title="Brand Name Lab · Creative Naming Studio", page_icon="✳", layout="wide", initial_sidebar_state="collapsed")

# All domain results are preliminary; 'not found' cannot guarantee registration eligibility.
RDAP = {
    'com': 'https://rdap.verisign.com/com/v1/domain/{domain}',
    'ca': 'https://rdap.ca.fury.ca/rdap/domain/{domain}',
    'in': 'https://rdap.nixiregistry.in/rdap/domain/{domain}',
}
LINKS = {
    'Canada CIPO': 'https://ised-isde.canada.ca/cipo/trademark-search/',
    'USA USPTO': 'https://tmsearch.uspto.gov/',
    'India IP India': 'https://tmrsearch.ipindia.gov.in/',
    'WIPO Global': 'https://branddb.wipo.int/',
    'EU EUIPO': 'https://www.tmdn.org/tmview/',
    'UK IPO': 'https://trademarks.ipo.gov.uk/ipo-tmtext',
}
HEADERS = {'User-Agent': 'BrandNameLab/1.5', 'Accept': 'application/rdap+json, application/json;q=0.9'}
SCREENING_VERSION = 2

START = ['ba','be','bi','bo','da','de','di','do','fa','fe','fi','ga','ge','gi','go','ha','he','ka','ke','ki','ko','la','le','li','lo','ma','me','mi','mo','na','ne','ni','no','pa','pe','pi','po','ra','re','ri','ro','sa','se','si','so','ta','te','ti','to','va','ve','vi','vo','ya','ye']
MID = ['ra','ri','ro','la','le','li','lo','ma','me','mi','mo','na','ne','ni','no','va','ve','vi','vo','pa','pe','pi','po','ta','te','ti','to','ka','ke','ki','ko','da','de','di','do','sa','se','si','so']
END = ['na','ne','ni','no','ra','re','ri','ro','la','le','li','lo','ma','me','mi','mo','va','ve','vi','vo','ka','ke','ki','ko','ta','te','ti','to','pa','pe','pi','po']
CONSONANTS = 'bcdfghjklmnprstv'
VOWELS = 'aeiou'


SOFT_CONSONANTS = 'lmnrsv'
SOFT_SYLLABLE_CONSONANTS = 'llllmmmmnnnnrrrrssssvvvvllmnrrkkttppdd'
SOFT_SYLLABLE_VOWELS = 'aaaeeeeiiiiooooouu'
SOFT_ENDINGS = 'ainorly'


def pronounceable(name, strict=True):
    """Conservative English-oriented spelling fluency heuristic, not universal phonetics."""
    n = str(name).strip().lower()
    if not 4 <= len(n) <= 10 or not re.fullmatch(r'[a-z]+', n):
        return False
    if re.search(r'([a-z])\1', n) or re.search(r'[aeiou]{2,}', n):
        return False
    if re.search(r'[^aeiouy]{3,}', n) or sum(c in VOWELS for c in n) < 2:
        return False
    if n[0] in VOWELS and n[1] not in SOFT_CONSONANTS and strict:
        return False
    if n[-1] not in SOFT_ENDINGS or 'y' in n[1:-1]:
        return False
    if strict:
        if re.search(r'[^aeiouy]{2}', n) or sum(c in 'bdgkpt' for c in n) > 1:
            return False
    else:
        clusters = re.findall(r'[^aeiouy]{2}', n)
        allowed = {'bl','br','dr','fl','gl','gr','kl','kr','pl','pr','sl','sm','sn',
                   'sp','st','tr','vr','nd','nt','ld','ll','mm','nn','rr'}
        if len(clusters) > 1 or any(c not in allowed for c in clusters):
            return False
    syllables = [n[i:i+2] for i in range(len(n)-1)
                 if n[i] not in VOWELS and n[i+1] in VOWELS]
    return len(syllables) == len(set(syllables))


def phonetic_quality(name, strict=True):
    """Higher means easier to read, not safer or available to trademark."""
    n = str(name).lower()
    if not pronounceable(n, strict=strict):
        return -100.0
    score = 50.0
    score += 2.3 * sum(ch in SOFT_CONSONANTS for ch in n)
    score -= 1.8 * sum(ch in 'bdgkpt' for ch in n)
    score -= 2.0 * sum(ch in 'jqxz' for ch in n)
    score += 3 if n[-1] in 'aio' else (2 if n[-1] in 'nlr' else 0)
    score += 2 if n[0] in 'lmnrsvaei' else 0
    score += 3 if len(n) in (5, 6) else 0
    score += min(3, len(set(c for c in n if c not in VOWELS)))
    if len(set(n)) <= 3:
        score -= 8
    return score


def generated_soft_pattern(rng, length, first_letter=''):
    """Build natural consonant/vowel syllable sequences, not arbitrary shuffles."""
    begins_vowel = first_letter in VOWELS if first_letter else rng.random() < 0.16
    pattern = ''.join(('V' if (i % 2 == 0) == begins_vowel else 'C')
                      for i in range(length))
    chars = []
    for i, role in enumerate(pattern):
        if i == 0 and first_letter:
            ch = first_letter
        elif role == 'V':
            ch = rng.choice(SOFT_SYLLABLE_VOWELS)
        else:
            consonants = 'llllmmmmnnnnrrrrss' if i == length-1 else SOFT_SYLLABLE_CONSONANTS
            ch = rng.choice(consonants)
        chars.append(ch)
    return ''.join(chars)

def parse_letter_pool(raw):
    """Parse the exact letter tiles provided by the user; duplicate entries are tiles."""
    if not raw.strip():
        return ()
    entries = [part.strip().lower() for part in raw.split(',')]
    if any(not re.fullmatch(r'[a-z]', item) for item in entries):
        raise ValueError('Enter single letters separated by commas, e.g. m, l, a, e, y.')
    if len(entries) > 40:
        raise ValueError('Use no more than 40 letter tiles at once.')
    return tuple(entries)


def pool_matches(name, pool):
    """Shorter names use only pool tiles; longer names use every pool tile."""
    if not pool:
        return True
    name_count, pool_count = Counter(name), Counter(pool)
    if len(name) <= len(pool):
        return all(count <= pool_count.get(ch, 0) for ch, count in name_count.items())
    return all(name_count.get(ch, 0) >= count for ch, count in pool_count.items())


def letter_pool_extra(rng, existing):
    """Add soft, familiar letters only when the target length exceeds pool size."""
    letters = 'aaaaeeeeiiiioooouuulllmmnnnrrrsssvvttkdp'
    vowel_count = sum(ch in 'aeiou' for ch in existing)
    # Avoid a hard-to-say result when all supplied tiles are consonants.
    if vowel_count < max(1, round((len(existing) + 1) * .34)):
        return rng.choice('aaeeeeiiiiooouu')
    return rng.choice(letters)


def soft_name_score(name, comment='', strict=True):
    score = phonetic_quality(name, strict=strict)
    if score < 0:
        return score
    category = theme_category(comment) if comment else None
    if category:
        roots = [r for r, _ in THEME_ROOTS[category]]
        for root in roots:
            if any(root[i:i+3] in name for i in range(max(0, len(root)-2))):
                score += 1.5
    return score

def generate_from_pool(count, min_len, max_len, excluded, pool, first_letter='', comment='', seed=None, strict=True):
    """Use only supplied letters when enough; add only deficit otherwise.

    If a fixed first letter is selected, it consumes one corresponding tile.
    Lengths shorter than the supplied pool draw a subset without replacement.
    """
    rng = random.Random(seed)
    pool = tuple(pool)
    if not pool:
        raise ValueError('A letter pool is required for this generation mode.')
    if first_letter and first_letter not in pool:
        raise ValueError('Choose a starting letter from your supplied letter pool.')
    seen = {str(x).strip().lower() for x in excluded}
    candidates = {}
    attempts = 0
    attempt_limit = min(90000, max(9000, count * 250))
    while attempts < attempt_limit:
        attempts += 1
        target = rng.randint(min_len, max_len)
        # A selected first letter MUST be drawn from the pool and never added.
        available = list(pool)
        if first_letter:
            available.remove(first_letter)
            slots = target - 1
        else:
            slots = target
        if slots <= len(available):
            remaining = rng.sample(available, slots)
        else:
            remaining = available.copy()
            for _ in range(slots - len(available)):
                remaining.append(letter_pool_extra(rng, remaining + ([first_letter] if first_letter else [])))
        rng.shuffle(remaining)
        candidate = first_letter + ''.join(remaining)
        if candidate in seen or candidate in candidates or candidate in LOCAL_LANGUAGE_RISKS:
            continue
        if not pool_matches(candidate, pool):
            continue
        # Discard the least pronounceable results, but don't require four
        # distinct characters when users intentionally supply duplicates.
        score = soft_name_score(candidate, comment, strict=strict)
        if score < 0:
            continue
        candidates[candidate] = (score, rng.random())
        # For smaller pools, near-exhaustive searching avoids premature repeats.
        if len(candidates) >= count * 5 and attempts >= count * 30:
            break
    ranked = sorted(candidates.items(), key=lambda item: item[1], reverse=True)
    return [name for name, _ in ranked[:count]]


def force_first_letter(candidate, letter):
    if not letter:
        return candidate
    return letter + candidate[1:] if candidate else candidate


def generate(count=50, min_len=5, max_len=8, seed=None, excluded=(), letter_pool=(), first_letter='', strict=True):
    if letter_pool:
        return generate_from_pool(count, min_len, max_len, excluded,
                                  letter_pool, first_letter, seed=seed, strict=strict)
    rng = random.Random(seed)
    seen = {str(x).strip().lower() for x in excluded}
    ranked = {}
    attempts = 0
    while attempts < min(80000, max(6000, count * 230)):
        attempts += 1
        candidate = generated_soft_pattern(rng, rng.randint(min_len, max_len), first_letter)
        if candidate in seen or candidate in ranked or candidate in LOCAL_LANGUAGE_RISKS:
            continue
        score = soft_name_score(candidate, strict=strict)
        if score < 0:
            continue
        ranked[candidate] = (score, rng.random())
        if len(ranked) >= count * 9 and attempts >= count * 45:
            break
    return [n for n, _ in sorted(ranked.items(), key=lambda x: x[1], reverse=True)[:count]]

# Small, transparent multilingual inspiration bank. These roots are inspiration,
# not trademark clearance, and their adapted forms are invented brand candidates.
THEME_ROOTS = {
    'clothing': [
        ('tela','Spanish/Italian: fabric'), ('fil','French: thread'),
        ('ito','Japanese: thread'), ('nuno','Japanese: cloth'),
        ('kapda','Hindi: cloth'), ('buna','Nepali/Hindi: weaving'),
        ('vastra','Sanskrit: clothing'), ('pata','Sanskrit: cloth'),
        ('kuma','Swahili: weaving (verify local usage)'),
        ('lin','English: linen association'), ('sil','English: silk association'),
        ('suta','Hindi/Nepali: yarn association'), ('weva','English: weave association'),
        ('dora','Nepali/Hindi: thread/string association'),
    ],
    'nature': [('mori','Japanese: forest'), ('sora','Japanese: sky'), ('terra','Latin: earth'),
               ('nadi','Hindi/Nepali: river'), ('vana','Sanskrit: forest'),
               ('flor','Latin: flower'), ('luna','Latin: moon'), ('sol','Latin: sun')],
    'comfort': [('sukha','Sanskrit: ease/happiness'), ('calma','Spanish/Italian: calm'),
                ('molu','soft-sounding invented root'), ('nido','Spanish: nest'),
                ('soma','Greek: body'), ('mira','soft-sounding root')],
    'travel': [('yatra','Sanskrit: journey'), ('via','Latin: road'),
               ('safar','Hindi/Urdu: journey'), ('roam','English: roaming'),
               ('tavi','invented travel-sounding root')],
}
THEME_TERMS = {
    'clothing': ('clothing','clothes','apparel','fashion','fabric','textile','thread','weave','garment','fleece','outfit','wear','cotton','silk','tailor','knit'),
    'nature': ('nature','earth','forest','water','river','ocean','flower','green','plant','mountain'),
    'comfort': ('comfort','cozy','cosy','soft','warm','relax','calm','sleep'),
    'travel': ('travel','journey','trip','wander','adventure'),
}


def theme_category(comment):
    cleaned = comment.casefold().strip()
    for key, words in THEME_TERMS.items():
        if any(re.search(r'\b' + re.escape(word) + r'\b', cleaned) for word in words):
            return key
    return None


def themed_generate(count, min_len, max_len, excluded, letter_pool, first_letter, comment, seed=None, strict=True):
    """Offline thematic blends. Returns [] for an unknown topic (no fake relevance)."""
    category = theme_category(comment)
    if not category:
        return []
    if letter_pool:
        # A letter pool is a hard constraint: a theme only nudges ranking.
        return generate_from_pool(count, min_len, max_len, excluded, letter_pool,
                                  first_letter, comment=comment, seed=seed, strict=strict)
    rng = random.Random(seed)
    roots = [root for root, _ in THEME_ROOTS[category]]
    endings = ['ra','ri','ro','la','li','lo','na','ni','no','ma','mi','mo','va','vi','ka','ki','ko','re','el','en','io']
    beginnings = ['a','e','o','ka','ma','ne','va','lo','mi','ta']
    found = []
    seen = {x.strip().lower() for x in excluded}
    for _ in range(count * 600):
        root = rng.choice(roots)
        mode = rng.randrange(5)
        if mode == 0:
            candidate = root + rng.choice(endings)
        elif mode == 1:
            candidate = rng.choice(beginnings) + root
        elif mode == 2:
            other = rng.choice(roots)
            candidate = root[:rng.randint(2, min(4, len(root)))] + other[-rng.randint(2, min(3, len(other))):]
        elif mode == 3:
            candidate = root[:rng.randint(2, min(4, len(root)))] + rng.choice(END)
        else:
            candidate = rng.choice(START) + root[-rng.randint(2,min(4,len(root))):] + rng.choice(['a','i','o',''])
        candidate = re.sub('[^a-z]', '', candidate.lower())
        candidate = force_first_letter(candidate, first_letter)
        if candidate in seen or candidate in LOCAL_LANGUAGE_RISKS: continue
        if not min_len <= len(candidate) <= max_len: continue
        if not pronounceable(candidate, strict=strict): continue
        seen.add(candidate)
        found.append(candidate)
        if len(found) >= count: break
    return found


def ai_themed_generate(comment, count, min_len, max_len, excluded, letter_pool, first_letter, api_key, strict=True):
    """Optional paid model-based creative generation for arbitrary user topics/languages."""
    if not api_key:
        return [], 'No OpenAI API key — only built-in themes available'
    prompt = (
        'Invent original, easy-to-spell, pronounceable apparel/lifestyle brand candidates inspired by '
        'the following user concept. Draw creative inspiration from languages worldwide, including '
        'Nepali, Sanskrit and other regional languages when appropriate, but never claim words are '
        'verified translations. Blend and change roots into coined words, not exact dictionary words. '
        'Prefer flowing two- or three-syllable names with soft consonants L/M/N/R/S/V and no adjacent vowels or doubled letters. Do not imply domain or trademark availability. Output a JSON object with key names, an array '
        f'of up to {min(count*2, 250)} lowercase alphabetic names, each {min_len} to {max_len} letters. '
        f'Letter pool: {list(letter_pool)} (repeated letters are separate tiles). '
        'HARD CONSTRAINT: when a candidate is no longer than the pool size, use '
        'ONLY supplied letter tiles, each at most as often as it occurs in the pool. '
        'When longer than the pool, use EVERY supplied tile and add only the '
        'number of extra letters needed. '
        f'Every name MUST start with {first_letter} when that letter is nonempty. '
        f'User concept: {comment[:500]}'
    )
    try:
        resp = requests.post('https://api.openai.com/v1/chat/completions',
            headers={'Authorization': 'Bearer ' + api_key, 'Content-Type':'application/json'},
            json={'model':'gpt-4.1-mini', 'messages':[{'role':'user','content':prompt}],
                  'response_format':{'type':'json_object'}, 'temperature':1}, timeout=55)
        if resp.status_code != 200:
            return [], f'OpenAI generation API error HTTP {resp.status_code}'
        raw = json.loads(resp.json()['choices'][0]['message']['content']).get('names', [])
        if not isinstance(raw, list): return [], 'AI returned an unexpected format'
        seen = {str(x).lower() for x in excluded}
        out = []
        for entry in raw:
            n = str(entry).strip().lower()
            if (n in seen or n in LOCAL_LANGUAGE_RISKS or not min_len <= len(n) <= max_len
                or not pronounceable(n, strict=strict) or not pool_matches(n, letter_pool)
                or (first_letter and not n.startswith(first_letter))):
                continue
            out.append(n)
            seen.add(n)
            if len(out) >= count: break
        return out, 'AI themed generation completed — names are not cleared'
    except (requests.RequestException, KeyError, ValueError, TypeError, IndexError) as exc:
        return [], f'AI generation failed ({type(exc).__name__})'


def rdap_check(domain):
    tld = domain.rsplit('.',1)[-1]
    url = RDAP.get(tld, 'https://rdap.org/domain/{domain}').format(domain=domain)
    try:
        response = requests.get(url, headers=HEADERS, timeout=10, allow_redirects=True)
        if response.status_code == 200:
            try:
                data = response.json()
                if data.get('objectClassName') == 'domain' or data.get('ldhName') or data.get('unicodeName'):
                    return 'REGISTERED', url
            except ValueError: pass
            return 'UNKNOWN', url
        if response.status_code == 404:
            return 'NOT FOUND — verify at registrar', url
        if response.status_code in (403, 429):
            return 'RATE-LIMITED / BLOCKED', url
        return f'UNKNOWN (HTTP {response.status_code})', url
    except requests.RequestException as exc:
        return f'UNKNOWN ({type(exc).__name__}: {str(exc)[:90]})', url


def exact_name_mention(name, text):
    """Count names as separate words, not as substrings of unrelated names."""
    pattern = r'(?<![a-z0-9])' + re.escape(name.casefold()) + r'(?![a-z0-9])'
    return bool(re.search(pattern, str(text).casefold()))


def serper_search(name, api_key, kind='web'):
    """Preliminary indexed web discovery; never official trademark clearance.

    Returns (exact_mention_count or None, status, snippets, raw_result_count).
    """
    if not api_key or not api_key.strip():
        return None, 'NOT RUN — enter a valid Serper API key', [], 0
    if kind not in ('web', 'trademark'):
        raise ValueError('Invalid web search type')
    query = f'"{name}" trademark' if kind == 'trademark' else f'"{name}"'
    try:
        response = requests.post(
            'https://google.serper.dev/search',
            headers={'X-API-KEY':api_key.strip(), 'Content-Type':'application/json'},
            json={'q':query, 'num':10}, timeout=16)
        if response.status_code != 200:
            return None, f'ERROR — Serper HTTP {response.status_code} (verify key, credits and limits)', [], 0
        data = response.json()
        organic = data.get('organic', [])
        if not isinstance(data, dict) or not isinstance(organic, list):
            return None, 'ERROR — unexpected Serper response structure', [], 0
        hits = []
        for item in organic:
            if not isinstance(item, dict):
                continue
            title = str(item.get('title') or '')
            snippet = str(item.get('snippet') or '')
            combined = title + ' ' + snippet
            exact = exact_name_mention(name, combined)
            trademark_hint = bool(re.search(
                r'\b(trademark|trade mark|trade-mark|registration|registered mark|uspto|cipo)\b',
                combined, re.I))
            hits.append({
                'title':title, 'url':str(item.get('link') or ''),
                'snippet':snippet, 'exact_hint':exact,
                'trademark_hint':exact and trademark_hint
            })
        matched = sum(
            1 for item in hits
            if item['exact_hint'] and (kind == 'web' or item['trademark_hint']))
        return matched, 'COMPLETED — limited indexed web search', hits, len(hits)
    except (requests.RequestException, ValueError, TypeError, AttributeError) as exc:
        return None, f'ERROR — web search failed ({type(exc).__name__})', [], 0

# Curated EXACT spellings only. Matching substrings would produce many false flags.
# This is an intentionally small list; absence is NOT a language or slang clearance.
LOCAL_LANGUAGE_RISKS = {
    'muji': [('Nepali', 'VERY HIGH')],
    'lado': [('Nepali', 'VERY HIGH')],
    'lund': [('Hindi', 'VERY HIGH'), ('Urdu', 'VERY HIGH')],
    'randi': [('Hindi', 'VERY HIGH'), ('Nepali', 'VERY HIGH')],
    'gandu': [('Hindi', 'VERY HIGH'), ('Nepali', 'VERY HIGH')],
    'pendejo': [('Spanish', 'HIGH')],
    'putain': [('French', 'HIGH')],
    'merde': [('French', 'MEDIUM')],
    'culo': [('Spanish', 'MEDIUM')],
}
RISK_ORDER = {'MEDIUM': 1, 'HIGH': 2, 'VERY HIGH': 3}


def local_language_risk(name):
    normalized = re.sub(r'[^a-z]', '', name.lower())
    return [{'language': lang, 'risk': risk, 'source': 'curated local list'}
            for lang, risk in LOCAL_LANGUAGE_RISKS.get(normalized, [])]


def ai_language_risk(name, api_key):
    """Optional, paid preliminary language review; NOT a verified dictionary lookup."""
    if not api_key:
        return [], 'Not run — no AI API key'
    prompt = (
        'Review this exact coined clothing brand name for vulgar, sexual, insulting, '
        'offensive or severely embarrassing meanings and COMMON near-homophones in '
        'languages worldwide, specifically including Nepali romanization and Devanagari, '
        'Hindi, Urdu, English, Spanish, Portuguese, French, German, Italian, Arabic, '
        'Turkish, Japanese, Korean and Chinese. Do not invent etymologies or claim exhaustive coverage. '
        'Return ONLY JSON object with key "findings", an array of objects containing '
        '"language", "risk" (one of MEDIUM, HIGH, VERY HIGH), and "note" (short reason). '
        'Omit low risk and uncertain guesses. When no reliable high-confidence findings, use empty array. '
        f'Brand name: {name}'
    )
    try:
        response = requests.post('https://api.openai.com/v1/chat/completions',
            headers={'Authorization': 'Bearer ' + api_key, 'Content-Type':'application/json'},
            json={'model':'gpt-4.1-mini', 'messages':[{'role':'user','content':prompt}],
                  'response_format':{'type':'json_object'}, 'temperature':0}, timeout=35)
        if response.status_code != 200:
            return [], f'AI API error {response.status_code}'
        raw = response.json()['choices'][0]['message']['content']
        parsed = json.loads(raw)
        findings = []
        for item in parsed.get('findings', [])[:12]:
            language = str(item.get('language', '')).strip()[:45]
            risk = str(item.get('risk', '')).strip().upper()
            if language and risk in RISK_ORDER:
                findings.append({'language':language, 'risk':risk,
                    'source':'AI suggestion — verify with native speaker',
                    'note':str(item.get('note',''))[:240]})
        return findings, 'AI preliminary review completed — not independently verified'
    except (requests.RequestException, KeyError, ValueError, TypeError, IndexError) as exc:
        return [], f'AI review failed ({type(exc).__name__})'


def combine_risks(local, ai):
    combined = {}
    for item in local + ai:
        lang = item['language'].strip()
        k = lang.casefold()
        if k not in combined or RISK_ORDER[item['risk']] > RISK_ORDER[combined[k]['risk']]:
            combined[k] = item
    return sorted(combined.values(), key=lambda x: (-RISK_ORDER[x['risk']], x['language']))


def language_remarks(findings, ai_status):
    if findings:
        return '; '.join(f"{x['language']}: {x['risk']}" for x in findings)
    if ai_status.startswith('AI preliminary review completed'):
        return 'No medium+ risk flagged (limited AI/local check)'
    return 'NOT CHECKED globally — no local match'


def screening_priority(result, domains, trademark_web_enabled=True):
    """Explain the *next action*; domain registration does not prove trademark conflict."""
    registered = [t for t in domains if result.get('.'+t) == 'REGISTERED']
    unknown = [t for t in domains
               if result.get('.'+t, '').startswith(('UNKNOWN', 'RATE-LIMITED'))]
    web_hits = result.get('web_hits')
    tm_hits = result.get('trademark_web_hits')
    flags = []
    if registered:
        flags.append('DOMAIN REGISTERED: ' + ', '.join('.'+t for t in registered))
    if isinstance(web_hits, int) and web_hits > 0:
        flags.append('REVIEW exact-name web mentions')
    if isinstance(tm_hits, int) and tm_hits > 0:
        flags.append('REVIEW trademark-related web mentions')
    if flags:
        return ' | '.join(flags) + ' (not legal clearance)', 2
    if unknown or not isinstance(web_hits, int) or (
            trademark_web_enabled and not isinstance(tm_hits, int)):
        return 'INCOMPLETE — checks unavailable or inconclusive', 1
    return 'PRELIMINARY SHORTLIST — official trademark review still required', 0


def candidate_worker(name, key, domains, ai_key="", trademark_web_enabled=True):
    result = {'name':name, 'searched_at_utc':datetime.now(timezone.utc).isoformat(),
              'screening_version':SCREENING_VERSION}
    for tld in domains:
        status, url = rdap_check(f'{name}.{tld}')
        result[f'.{tld}'] = status
        result[f'.{tld} RDAP'] = url
    count, status, hits, raw_count = serper_search(name, key)
    result['web_hits'] = count if count is not None else 'NOT CHECKED'
    result['web_status'] = status
    result['web_results'] = hits
    result['web_results_returned'] = raw_count
    if trademark_web_enabled:
        tm_count, tm_status, tm_results, tm_raw_count = serper_search(name, key, kind='trademark')
    else:
        tm_count, tm_status, tm_results, tm_raw_count = (
            None, 'NOT RUN — trademark web discovery disabled', [], 0)
    result['trademark_web_hits'] = tm_count if tm_count is not None else 'NOT CHECKED'
    result['trademark_web_status'] = tm_status
    result['trademark_web_results'] = tm_results
    result['trademark_web_results_returned'] = tm_raw_count
    if tm_count is None:
        result['trademark'] = 'NOT CHECKED — official trademark search still required'
    elif tm_count:
        result['trademark'] = 'POSSIBLE ONLINE MENTIONS — verify official registers'
    else:
        result['trademark'] = 'NO ONLINE MENTIONS FOUND — official registers NOT checked'
    result['priority'], result['priority_rank'] = screening_priority(
        result, domains, trademark_web_enabled)
    ai_findings, ai_status = ai_language_risk(name, ai_key)
    findings = combine_risks(local_language_risk(name), ai_findings)
    result['language_risk'] = findings
    result['language_review_status'] = ai_status
    result['remarks'] = language_remarks(findings, ai_status)
    result['language_risk_rank'] = max(
        (RISK_ORDER[f['risk']] for f in findings), default=0)
    return result

def export_csv(records):
    cols = ['name', '.com', '.ca', '.in', 'remarks', 'language_review_status', 'web_hits', 'web_results_returned', 'web_status', 'trademark_web_hits', 'trademark_web_status', 'trademark', 'priority', 'searched_at_utc']
    out = io.StringIO()
    writer = csv.DictWriter(out, fieldnames=cols, extrasaction='ignore')
    writer.writeheader(); writer.writerows(records)
    return out.getvalue().encode('utf-8-sig')



st.markdown("""
<style>
@import url('https://fonts.googleapis.com/css2?family=DM+Sans:wght@400;500;600;700&family=Manrope:wght@400;500;600;700;800&family=Playfair+Display:ital,wght@1,500&display=swap');
:root { --bn-ink: #25302d; --bn-muted: #74817c; --bn-cream: #f8f9f6; --bn-green: #2e5749; --bn-border: #e5eae4; }
html, body, [class*="st-"] { font-family:'DM Sans',sans-serif; }
.stApp { background: radial-gradient(ellipse 58% 26% at 85% -8%, #e0eae1 0%, transparent 75%),
                    radial-gradient(ellipse 48% 20% at 8% 0%, #f1e7df 0%, transparent 70%), #f8f9f6; color:var(--bn-ink); }
[data-testid="stHeader"] { background:transparent; }
[data-testid="stSidebar"] { background:#f2f5f1; border-right:1px solid var(--bn-border); }
[data-testid="stSidebar"] h2, [data-testid="stSidebar"] h3 { color:var(--bn-ink); }
.block-container { max-width:1170px; padding-top:1.75rem; padding-bottom:5rem; }
.bn-brandbar { display:flex; align-items:center; justify-content:space-between; gap:12px; padding:5px 2px 8px; }
.bn-logo { display:flex; align-items:center; gap:10px; color:#28483e; font:800 17px/1 'Manrope',sans-serif; letter-spacing:-.045em; }
.bn-mark { display:inline-grid; place-items:center; width:34px; height:34px; background:#2e5749; color:#fff; border-radius:11px; font-size:22px; line-height:1; font-weight:400; }
.bn-brandbar .bn-meta { color:#73837a; letter-spacing:.12em; font-size:10px; font-weight:700; text-transform:uppercase; }
.bn-hero { text-align:center; max-width:810px; margin:24px auto 42px; }
.bn-eyebrow { display:inline-flex; align-items:center; gap:8px; padding:9px 15px; border:1px solid #dce6db; background:#ffffffaa; color:#507362; border-radius:99px; letter-spacing:.14em; font-size:10px; font-weight:800; text-transform:uppercase; }
.bn-hero h1 { margin:18px 0 12px; font:800 clamp(43px,6.4vw,78px)/1.09 'Manrope', sans-serif; letter-spacing:-.068em; color:#243c33; }
.bn-hero h1 em { font-family:'Playfair Display',serif; font-weight:500; letter-spacing:-.055em; color:#81a28f; }
.bn-hero p { color:#6a7b70; font-size:clamp(14px,1.5vw,17px); line-height:1.65; margin:0 auto; max-width:615px; }
.bn-section-kicker { font-size:11px; font-weight:800; letter-spacing:.18em; text-transform:uppercase; color:#84938a; margin:16px 0 9px; }
.bn-panel { padding:25px 24px; border:1px solid #e0e8de; background:linear-gradient(150deg,#edf5eb,#f7f9f3); border-radius:22px; }
.bn-panel .bn-panel-title {font:700 20px/1.25 'Manrope',sans-serif;color:#2e5045;letter-spacing:-.035em;margin:12px 0}
.bn-panel p { font-size:13px; color:#687b70; line-height:1.65; margin:0 0 12px; }
.bn-mini {font-size:11px; letter-spacing:.12em;text-transform:uppercase;font-weight:700;color:#728a7b}
.bn-stat { font:800 34px/1.2 'Manrope',sans-serif; color:#305848;letter-spacing:-.07em; }
.bn-chips {display:flex;flex-wrap:wrap;gap:8px;margin-top:14px}
.bn-chip {background:#ffffffc9; border:1px solid #dfe7dd; border-radius:30px; color:#547563; padding:7px 11px; font-size:11px;font-weight:700;}
.bn-cards { display:grid; grid-template-columns:repeat(4,minmax(0,1fr)); gap:10px; margin:12px 0 18px; }
.bn-name-card { border:1px solid #e2e8e1; border-radius:14px; background:#fff; padding:16px 10px; text-align:center; box-shadow:0 6px 22px #2e504508; }
.bn-name-card strong { font:700 16px/1.25 'Manrope',sans-serif; letter-spacing:-.035em; color:#345346; text-transform:capitalize;overflow-wrap:anywhere;}
.bn-name-card span {display:block;font-size:9px;text-transform:uppercase;letter-spacing:.14em;color:#abb8ae;margin-top:6px}
div[data-testid="stTabs"] button[data-baseweb="tab"] { padding:12px 18px; font-weight:700; color:#7d8c82; }
div[data-testid="stTabs"] button[data-baseweb="tab"][aria-selected="true"] {color:#2e5749;}
div[data-testid="stTabs"] [data-baseweb="tab-highlight"] {background:#477a63;}
div.stButton>button[kind="primary"] {background:#315c48; border:1px solid #315c48;color:white;border-radius:13px;padding:.74rem 1.55rem;font-weight:700; min-height:48px;box-shadow:0 7px 18px #315c4827;}
div.stButton>button[kind="primary"]:hover {background:#244735;border-color:#244735;color:#fff;}
div.stButton>button {border-radius:12px; min-height:41px;border-color:#d9e3d8;}
div[data-testid="stTextArea"] textarea, div[data-testid="stTextInput"] input { background:#fff; border-radius:12px; }
div[data-testid="stExpander"] {border-color:#dfe7dd;border-radius:14px;}
div[data-testid="stMetric"] {background:#fff;border:1px solid var(--bn-border);border-radius:14px;padding:15px;}
.bn-footer {border-top:1px solid #e1e8df;margin-top:48px;padding-top:24px;display:flex;justify-content:space-between;gap:14px; flex-wrap:wrap;color:#9aa89e;font-size:11px;}
@media(max-width:780px) {
  .bn-hero { margin:20px auto 27px; }
  .bn-hero h1 { font-size:clamp(39px,10vw,62px); }
  .bn-brandbar .bn-meta {display:none}
  .bn-cards {grid-template-columns:repeat(2,minmax(0,1fr));gap:8px}
  .bn-panel {padding:18px}
  .block-container {padding-left:1rem;padding-right:1rem}
}
</style>
""", unsafe_allow_html=True)


with st.sidebar:
    st.markdown("### ⚙️ Screening settings")
    st.caption("Optional configuration for preliminary checks. Creative generation works without any screening API.")
    selected_domains = st.multiselect('Domain extensions', ['com','ca','in'], default=['com','ca','in'])
    with st.expander('Web discovery', expanded=False):
        serper_key = st.text_input('Serper.dev API key (optional)',
            value=os.environ.get('SERPER_API_KEY',''), type='password',
            help='Web searches use Serper. Keep API keys private.')
        trademark_web_check = st.checkbox('Search trademark-related web pages', value=True,
            help='Additional paid web-search request per name; NOT an official trademark search.')
        if not serper_key.strip():
            st.caption('No web key: searches are marked NOT CHECKED, not zero.')
    with st.expander('Language screening', expanded=False):
        ai_key = st.text_input('OpenAI API key (optional; paid)',
            value=os.environ.get('OPENAI_API_KEY',''), type='password',
            help='Limited preliminary language review; not verified across all languages.')
        st.caption('Without a key, only a tiny list of known problematic words is screened.')
    workers = st.slider('Concurrent checks', 1, 5, 2, help='Lower values reduce rate-limiting.')

# Persistent, local data: survives browser refreshes and app restarts.
DATA_DIR = Path(__file__).resolve().parent / 'data'
DATA_FILE = DATA_DIR / 'workspace.json'


def load_workspace():
    try:
        if DATA_FILE.exists():
            state = json.loads(DATA_FILE.read_text(encoding='utf-8'))
            if isinstance(state, dict):
                return {
                    'batches': state.get('batches', []),
                    'results': state.get('results', []),
                    'excluded': state.get('excluded', []),
                }
    except (OSError, ValueError, TypeError) as err:
        st.error(f'Could not open saved workspace: {err}')
    return {'batches': [], 'results': [], 'excluded': []}


def save_workspace():
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    payload = {k: st.session_state.workspace[k] for k in ('batches', 'results', 'excluded')}
    temporary = DATA_FILE.with_suffix('.tmp')
    temporary.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding='utf-8')
    temporary.replace(DATA_FILE)


def all_names(workspace):
    return list(dict.fromkeys(name for batch in workspace['batches'] for name in batch['names']))


def fully_not_found(result, domains):
    # Never treat missing, unknown, errors or blocked statuses as available.
    return bool(domains) and all(result.get('.' + d, '') == 'NOT FOUND — verify at registrar' for d in domains)


def result_sort_key(result, domains):
    # Sort preliminary unregistered-domain candidates first, then all others.
    return (0 if fully_not_found(result, domains) else 1, result['name'].lower())


if 'workspace' not in st.session_state:
    st.session_state.workspace = load_workspace()
if 'screen_selection' not in st.session_state:
    st.session_state.screen_selection = []
if 'chosen_batches' not in st.session_state:
    st.session_state.chosen_batches = []
if 'last_screened_batch_ids' not in st.session_state:
    st.session_state.last_screened_batch_ids = []


def on_batch_change():
    # Crucial: old multiselect names must not carry over to a different batch.
    st.session_state.screen_selection = []


def scoped_names(workspace, chosen_ids):
    allowed_ids = set(chosen_ids)
    return list(dict.fromkeys(
        name for batch in workspace['batches'] if batch['id'] in allowed_ids
        for name in batch['names']
    ))


def build_queue(chosen_names, selected_names, result_map, include_previously_checked):
    # Hard safety boundary: ONLY explicitly selected names from selected batches.
    allowed = set(chosen_names)
    seen = set()
    return [name for name in selected_names
            if name in allowed and (include_previously_checked or name not in result_map
                or result_map[name].get('screening_version', 0) < SCREENING_VERSION)
            and not (name in seen or seen.add(name))]




def names_gallery(gallery_names, limit=36):
    from html import escape
    cards = []
    for raw_name in gallery_names[:limit]:
        safe_name = escape(str(raw_name).lower())
        cards.append(
            '<div class="bn-name-card"><strong>' + safe_name +
            '</strong><span>name idea</span></div>'
        )
    if cards:
        st.markdown('<div class="bn-cards">' + ''.join(cards) + '</div>',
                    unsafe_allow_html=True)
    if len(gallery_names) > limit:
        st.caption(f'Showing the first {limit} of {len(gallery_names)} names. Use the download or copy control below to see all.')


def gallery_summary(workspace):
    from html import escape
    batch_total = len(workspace['batches'])
    name_total = len(all_names(workspace))
    return (
        '<div class="bn-panel"><div class="bn-mini">YOUR NAMING STUDIO</div>'
        '<div class="bn-panel-title">Ideas with intention, not noise.</div>'
        '<p>Use a gentle sound palette, invent from your own letters, '
        'and build a shortlist you love.</p>'
        f'<div class="bn-stat">{name_total}</div>'
        '<div class="bn-mini">Ideas in your archive</div>'
        f'<div class="bn-chips"><div class="bn-chip">{batch_total} collections</div>'
        '<div class="bn-chip">Letter studio</div>'
        '<div class="bn-chip">Soft sounds</div></div></div>'
    )


st.markdown("""
<div class="bn-brandbar">
 <div class="bn-logo"><span class="bn-mark">✳</span> BRAND NAME LAB</div>
 <div class="bn-meta">THE CREATIVE NAMING STUDIO · BETA</div>
</div>
<div class="bn-hero">
 <div class="bn-eyebrow">✦ MORE THAN A NAME GENERATOR</div>
 <h1>Find a name that<br><em>feels right.</em></h1>
 <p>Turn a feeling into a name. Discover naturally flowing ideas, shape them with your own letters, and keep the ones you love.</p>
</div>
""", unsafe_allow_html=True)

create_tab, library_tab, check_tab = st.tabs(
    ['✦  Create names', '♡  My collection', '⌕  Check names'])

with create_tab:
    section_a, section_b = st.columns([1.55, 0.9], gap='large')
    with section_a:
        st.markdown('<div class="bn-section-kicker">01 / THE CREATIVE BRIEF</div>', unsafe_allow_html=True)
        st.subheader('Tell us the feeling.')
        st.caption('Start with a concept, or leave it blank to explore naturally flowing names.')
        count = st.slider('Number of names', 10, 200, 50, step=10)
        sizes = st.slider('Letter length', 4, 10, (5, 7))
        quality_choice = st.selectbox(
            'Pronunciation quality',
            ['Smooth & easy to spell (recommended)', 'Balanced (more flexibility with letter pools)'],
            help='Smooth rejects doubled letters, adjacent vowels, and awkward clusters. '
                 'Letter pools and first-letter choices stay mandatory.'
        )
        strict_smooth = quality_choice.startswith('Smooth')
        requested_letter_pool = st.text_input(
            'Letter pool (optional; separate each letter with a comma)',
            placeholder='e.g. m, l, a, y, e',
            help='Use ONLY these letters when the name length is at most the pool size. '
                 'When the name must be longer, the app uses every supplied letter and '
                 'adds only enough extra letters to reach the requested length. '
                 'Repeated letters count as separate tiles.'
        )
        # Derive the dropdown live so a fixed first letter always comes from
        # the pool, rather than accidentally adding a foreign letter.
        try:
            preview_pool = parse_letter_pool(requested_letter_pool)
            pool_error = ''
        except ValueError as exc:
            preview_pool, pool_error = (), str(exc)
        if pool_error:
            st.error(pool_error)
        first_options = ['Any'] + (sorted(set(preview_pool)) if preview_pool else list(string.ascii_lowercase))
        preferred_first = st.selectbox(
            'Start names with (optional)', first_options,
            format_func=lambda x: 'Any starting letter' if x == 'Any' else x.upper(),
            help='Choose the first character. When you entered a pool, only letters '
                 'from that pool can be chosen, and the chosen letter is consumed from it.'
        )
        first_letter = '' if preferred_first == 'Any' else preferred_first
        if preview_pool:
            lo, hi = sizes
            if lo == hi:
                explanation = (f'{len(preview_pool)} supplied tiles → names of {lo} letters: '
                               + ('use only a subset of your tiles' if lo < len(preview_pool)
                                  else 'use all of your tiles' if lo == len(preview_pool)
                                  else f'use all tiles plus {lo-len(preview_pool)} new letters'))
            else:
                explanation = (f'{len(preview_pool)} supplied tiles → names of {lo}–{hi} letters; '
                               'use only pool tiles when enough, otherwise add the exact deficit.')
            st.caption(explanation)
        inspiration = st.text_area(
            'Describe your name inspiration (optional)',
            placeholder='e.g. clothing, soft fleece, premium everyday apparel, inspired by Nepali and Japanese textile words',
            help='Blank = completely random. With text, use topic-inspired roots. An optional OpenAI API key supports custom themes and broader language inspiration.'
        )
        st.caption('Blank inspiration = random names. Text = related invented names (not verified words or trademarks).')
        st.caption('Smooth mode prioritizes comfortable spelling and pronunciation. If the chosen letter pool cannot form enough smooth names, fewer are returned.')
        st.caption('Example: m, l, a, y, e + length 5 uses exactly those five letters. Length 7 adds two extra letters. Twelve supplied letters + length 5 takes a five-letter subset.')
        st.caption('These choices affect new names only. Saved collections stay unchanged.')
        with st.expander('Names to avoid (optional)'):
            excluded = st.text_area('Exclude these names (one per line)', value='milay\nvilonuma\nvinoluma\naritzia\nlululemon')
        if st.button('✦  Generate names', type='primary', use_container_width=True):
            exclusions = set(excluded.lower().splitlines()) | set(names) | set(ws['excluded'])
            try:
                pool = parse_letter_pool(requested_letter_pool)
            except ValueError as exc:
                st.error(str(exc))
                st.stop()
            topic = inspiration.strip()
            generation_mode = 'random'
            if topic:
                # An AI key enables arbitrary topics and multilingual inspiration. Built-in
                # offline themes work without a key and avoid adding latency/API cost.
                if ai_key:
                    fresh, generation_status = ai_themed_generate(topic, count, sizes[0], sizes[1], exclusions, pool, first_letter, ai_key, strict=strict_smooth)
                    generation_mode = 'AI thematic'
                    if not fresh:
                        st.warning(generation_status)
                else:
                    fresh = themed_generate(count, sizes[0], sizes[1], exclusions, pool, first_letter, topic, strict=strict_smooth)
                    generation_mode = 'built-in thematic'
                    if not theme_category(topic):
                        st.warning('This topic is not in the offline inspiration bank. Add an OpenAI API key for arbitrary topics/language-inspired names, or try clothing, nature, comfort, or travel. No unrelated random names were substituted.')
            else:
                fresh = generate(count, sizes[0], sizes[1], seed=None, excluded=exclusions,
                                 letter_pool=pool, first_letter=first_letter, strict=strict_smooth)
            if fresh:
                batch = {
                    'id': uuid.uuid4().hex[:12],
                    'label': f'Batch {len(ws["batches"]) + 1} — {datetime.now().strftime("%Y-%m-%d %H:%M")}',
                    'created_at_utc': datetime.now(timezone.utc).isoformat(),
                    'names': fresh,
                    'letter_pool': list(pool),
                    'first_letter': first_letter,
                    'inspiration': topic,
                    'generation_mode': generation_mode,
                }
                ws['batches'].append(batch)
                st.session_state.chosen_batches = [batch['id']]
                st.session_state.screen_selection = fresh.copy()
                save_workspace()
                if len(fresh) < count:
                    st.warning(f'Only {len(fresh)} new unique names generated. Try a longer name length or a larger letter pool; a small fixed pool has limited unique combinations.')
                st.rerun()
            st.warning('No new names generated. Try a larger letter pool, a wider letter range, or a different inspiration topic. If all your supplied letters are consonants and no extra letters are permitted, there may be no easily pronounceable names.')
        with st.expander('Have your own names? Import a list'):
            custom = st.text_area('Paste names, one per line', height=90)
        if st.button('Save pasted names to a collection', use_container_width=True):
            additions = list(dict.fromkeys(re.sub('[^a-z]', '', x.lower()) for x in custom.splitlines()))
            additions = [x for x in additions if len(x) >= 3 and x not in names and x not in ws['excluded']]
            if additions:
                batch = {'id': uuid.uuid4().hex[:12],
                         'label': f'Custom batch {len(ws["batches"]) + 1} — {datetime.now().strftime("%Y-%m-%d %H:%M")}',
                         'created_at_utc': datetime.now(timezone.utc).isoformat(), 'names': additions}
                ws['batches'].append(batch)
                st.session_state.chosen_batches = [batch['id']]
                st.session_state.screen_selection = additions.copy()
                save_workspace()
                st.rerun()
            st.info('No new valid names to add.')

    with section_b:
        st.markdown(gallery_summary(ws), unsafe_allow_html=True)
        st.markdown('<div class="bn-section-kicker">A SIMPLE PROCESS</div>', unsafe_allow_html=True)
        st.markdown('**01. Describe the vibe**')
        st.caption('A mood, concept or industry is enough.')
        st.markdown('**02. Shape the sound**')
        st.caption('Adjust name length, first letter and your letter tiles.')
        st.markdown('**03. Save what feels right**')
        st.caption('Your ideas stay organized across batches in this workspace.')
        if ws['batches']:
            st.markdown('<div class="bn-section-kicker">MOST RECENT IDEAS</div>', unsafe_allow_html=True)
            latest_names = ws['batches'][-1].get('names', [])
            names_gallery(latest_names, limit=8)
        else:
            st.info('Your first collection begins with a single idea.')

with library_tab:
    st.markdown('<div class="bn-section-kicker">02 / YOUR CREATIVE ARCHIVE</div>', unsafe_allow_html=True)
    st.subheader('Your collections')
    st.caption('Every batch stays together, so you can revisit ideas and pick your finalists.')
    if ws['batches']:
        label_to_id = {b['label'] + f' ({len(b["names"])} names)': b['id'] for b in ws['batches']}
        batch_ids = list(label_to_id.values())
        st.session_state.chosen_batches = [x for x in st.session_state.chosen_batches if x in batch_ids]
        chosen_batch_ids = st.multiselect('Choose batches to view and screen',
                          options=batch_ids,
                          format_func=lambda v: next((label for label, value in label_to_id.items() if value == v), v),
                          key='chosen_batches', on_change=on_batch_change)
        current_names = scoped_names(ws, chosen_batch_ids)
        st.caption(f'{len(ws["batches"])} saved batches · {len(names)} unique names · {len(prior_results)} screened names')
        if current_names:
            names_gallery(current_names, limit=36)
            with st.expander('Copy all names in selected collections'):
                st.text_area('Selected names', '\n'.join(n.upper() for n in current_names), height=155)
        st.download_button('Download all names (TXT)', '\n'.join(names), 'all_brand_names.txt', 'text/plain')
        st.download_button('Backup all batches + screenings (JSON)',
                           json.dumps(ws, ensure_ascii=False, indent=2), 'brand_name_lab_backup.json', 'application/json')
        with st.expander('Restore workspace from a backup'):
            uploaded = st.file_uploader('Choose a Brand Name Lab JSON backup', type=['json'])
            if st.button('Restore backup', disabled=uploaded is None):
                try:
                    parsed = json.loads(uploaded.getvalue().decode('utf-8'))
                    assert isinstance(parsed.get('batches'), list) and isinstance(parsed.get('results'), list)
                    st.session_state.workspace = {'batches': parsed['batches'],
                                                  'results': parsed['results'], 'excluded': parsed.get('excluded', [])}
                    st.session_state.chosen_batches = []
                    st.session_state.screen_selection = []
                    save_workspace()
                    st.rerun()
                except (ValueError, UnicodeDecodeError, AssertionError, KeyError) as exc:
                    st.error(f'Invalid backup: {exc}')
    else:
        current_names = []
        st.info('Your creative archive is empty. Start in Create names to make your first collection.')

with check_tab:
    st.markdown('<div class="bn-section-kicker">03 / DISCOVER CONFIDENCE</div>', unsafe_allow_html=True)
    st.subheader('Review your shortlisted names')
    st.caption('Select names from saved collections to run preliminary domain and web checks.')
    if ws['batches']:
        st.caption('Only the batches selected under **Saved batches** will be screened. Previously screened names are skipped by default.')
        chosen_labels = [b['label'] for b in ws['batches'] if b['id'] in st.session_state.chosen_batches]
        if chosen_labels:
            st.info('Screening scope: ' + ' · '.join(chosen_labels) + f' — {len(current_names)} total names')
        else:
            st.warning('No batch selected. Choose one or more saved batches above to enable screening.')
        already_checked = [n for n in current_names if n in prior_results and prior_results[n].get('screening_version', 0) >= SCREENING_VERSION]
        unchecked = [n for n in current_names if n not in prior_results or prior_results[n].get('screening_version', 0) < SCREENING_VERSION]
        show_checked = st.checkbox('Include previously screened names in selection (to rerun them)', value=False)
        available_names = current_names if show_checked else unchecked
        valid = set(available_names)
        st.session_state.screen_selection = [n for n in st.session_state.screen_selection if n in valid]
        controls = st.columns(3)
        with controls[0]:
            if st.button('Select all in chosen batches', use_container_width=True):
                st.session_state.screen_selection = available_names.copy()
                st.rerun()
        with controls[1]:
            if st.button('Select unchecked only', use_container_width=True):
                st.session_state.screen_selection = unchecked.copy()
                st.rerun()
        with controls[2]:
            if st.button('Clear selection', use_container_width=True):
                st.session_state.screen_selection = []
                st.rerun()
        names_to_check = st.multiselect('Select names to screen', available_names, key='screen_selection')
        st.caption(f'{len(names_to_check)} selected · {len(unchecked)} new or old-method results eligible for screening · {len(already_checked)} updated results')
        queued = build_queue(current_names, names_to_check, prior_results, show_checked)
        st.write(f'**Ready to screen: {len(queued)} names from {len(chosen_labels)} selected batch(es).**')
        with st.expander('Preview the exact names that will be screened'):
            st.code('\n'.join(queued) if queued else '(none)', language=None)
        if show_checked:
            st.warning('Previously screened selections will be checked again and their old results replaced.')
        if len(queued) > 50:
            st.warning('Checking many names may cause RDAP rate limits or consume paid web-search requests.')
        if queued and serper_key.strip():
            st.caption(f'Estimated Serper searches: {len(queued) * (2 if trademark_web_check else 1)} (one web search per name, plus one trademark-related web search if selected).')
        if st.button(f'Run preliminary screening ({len(queued)} names)',
                     disabled=not queued or not selected_domains, type='primary'):
            # Make a fixed snapshot at click time; never use all saved names here.
            run_queue = build_queue(scoped_names(ws, st.session_state.chosen_batches),
                                    queued, prior_results, show_checked)
            if not run_queue:
                st.error('No names in the selected batch(es) are queued.')
                st.stop()
            progress = st.progress(0, text=f'Checking {len(run_queue)} names in selected batches…')
            rows = []
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures = [pool.submit(candidate_worker, n, serper_key, selected_domains, ai_key, trademark_web_check) for n in run_queue]
                for i, future in enumerate(as_completed(futures)):
                    try:
                        rows.append(future.result())
                    except Exception as exc:
                        st.error(f'Unable to process a name: {exc}')
                    progress.progress((i + 1)/len(futures), text=f'Checked {i+1}/{len(futures)} names')
            st.session_state.last_screened_batch_ids = list(st.session_state.chosen_batches)
            prior_results.update({r['name']: r for r in rows})
            ws['results'] = list(prior_results.values())
            save_workspace()
            st.success(f'Saved screening results for {len(rows)} names.')
            st.rerun()

    if ws['results']:
        st.subheader('Domain overview')
        st.caption('A clear first glance at domain records. NOT FOUND does not mean purchasable or legally available.')
        view = st.radio('Display results', ['Selected batches only', 'All saved results'], horizontal=True, index=0)
        st.caption('This table is historical saved results, not the current screening queue. Switch to All saved results only if you want to browse other batches.')
        allowed = set(current_names) if view == 'Selected batches only' else None
        rows = [r for r in ws['results'] if allowed is None or r['name'] in allowed]
        # No medium-or-higher language flags first, then all-domain NOT FOUND.
        # Old history remains visibly NOT CHECKED rather than silently treated as clean.
        for r in rows:
            if 'remarks' not in r:
                r['remarks'] = 'NOT CHECKED — pre-v1.5 result (rerun screening)'
        rows = sorted(rows, key=lambda r: (
            r.get('priority_rank', 1),
            1 if r.get('language_risk_rank',0) > 0 else 0,
            0 if fully_not_found(r, selected_domains) else 1,
            r['name'].lower()))
        matches = sum(fully_not_found(r, selected_domains) for r in rows)
        st.write(f'**{matches}** of **{len(rows)}** shown have NOT FOUND in the selected domain extensions (not registrar-confirmed).')
        cols = ['name'] + ['.' + t for t in selected_domains] + ['searched_at_utc']
        st.dataframe([{k: r.get(k, '—') for k in cols} for r in rows], use_container_width=True, hide_index=True)
        st.caption('Technical screening fields are hidden from this view. They remain in your exports and Advanced details below.')
        st.download_button('Download sorted screening CSV', export_csv(rows), 'brand_name_screening.csv', 'text/csv')
        with st.expander('Advanced screening details — web, trademarks, remarks & priority', expanded=False):
            technical_cols = ['name', 'web_hits', 'web_status', 'trademark_web_hits',
                              'trademark_web_status', 'trademark', 'remarks', 'priority',
                              'language_review_status', 'searched_at_utc']
            st.dataframe([{k: r.get(k, '—') for k in technical_cols} for r in rows],
                         use_container_width=True, hide_index=True)
            st.caption('These are preliminary automated signals, not official trademark clearance.')
            if rows:
                chosen = st.selectbox('Inspect name evidence', [r['name'] for r in rows])
                record = next(r for r in rows if r['name'] == chosen)
                st.write(f"**Web:** {record.get('web_status', 'not checked')} — {record.get('web_hits','NOT CHECKED')} exact mentions in {record.get('web_results_returned', 0)} returned results")
                st.write(f"**Trademark-related web discovery:** {record.get('trademark_web_status', 'not checked')} — {record.get('trademark_web_hits','NOT CHECKED')} possible mentions")
                st.info('Trademark-related web discovery is NOT an official trademark-register search. Even with zero mentions, examine CIPO and USPTO directly, including similar names and Class 25 where relevant.')
                st.write(f"**Language screen:** {record.get('language_review_status', 'NOT CHECKED — old result')}")
                for finding in record.get('language_risk', []):
                    st.write(f"- {finding['language']}: {finding['risk']} — {finding.get('source','unverified')}")
                    if finding.get('note'):
                        st.caption(finding['note'])
                st.markdown('**General web search results**')
                for hit in record.get('web_results', []):
                    st.markdown(f"- [{'EXACT' if hit.get('exact_hint') else 'Related'}] [{hit['title']}]({hit['url']}) — {hit['snippet'][:180]}")
                st.markdown('**Trademark-related web results (unverified)**')
                for hit in record.get('trademark_web_results', []):
                    st.markdown(f"- [{'POSSIBLE' if hit.get('trademark_hint') else 'Related'}] [{hit['title']}]({hit['url']}) — {hit['snippet'][:180]}")
                for t in selected_domains:
                    rdap_link = record.get('.' + t + ' RDAP', '')
                    st.markdown(f"- **{chosen}.{t}** — {record.get('.' + t, 'not checked')}" +
                                (f' · [RDAP record]({rdap_link})' if rdap_link else ''))


    with st.expander('Official registries & manual verification', expanded=False):
        st.caption('Official trademark databases are not automatically queried. Review exact names, similar sounds, translations and related goods before using a name.')
        for registry_name, registry_url in LINKS.items():
            st.markdown(f'- [{registry_name}]({registry_url})')
        st.markdown('**Search any finalist manually**')
        query_name = st.text_input('Name to investigate', value=current_names[0] if current_names else '')
        if query_name:
            q = quote('"' + query_name + '"')
            st.markdown(
                f'[Google exact-name search](https://www.google.com/search?q={q}) · '
                f'[Bing exact-name search](https://www.bing.com/search?q={q}) · '
                f'[Search similar apparel usage](https://www.google.com/search?q={quote(query_name+" clothing brand")})'
            )
        st.info('RDAP NOT FOUND is not a registrar purchase confirmation. Online mentions are not legal clearance.')


st.markdown(
    '<div class="bn-footer"><span>✳ BRAND NAME LAB · THE CREATIVE STUDIO</span>'
    '<span>Names are creative suggestions. Domain and legal availability require independent verification.</span></div>',
    unsafe_allow_html=True
)
